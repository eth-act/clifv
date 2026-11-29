import FV.E2E.I128ArithInstr
import FV.E2E.RegLevelMachine
import FV.E2E.RegLevelPush

/-!
Flag producers are recorded separately from GPRs. ADC/SBC can use C from a low
word even after intervening register writes, but never an unknown entry C. CSET
reads overflow only from a known flag-setting high operation.
-/
namespace E2E.I128Arith

open Backend Backend.Proof

private structure FlagOperands where
  op : AddSub
  x : Expr
  y : Expr

private def FlagOperands.eval (s : Arm.ArmState) (e : FlagOperands) : Arm.PState :=
  (e.op.low (e.x.eval s) (e.y.eval s)).2

private inductive FlagExpr where
  | low (e : FlagOperands)
  | high (lo hi : FlagOperands)

private def FlagExpr.eval (s : Arm.ArmState) : FlagExpr → Arm.PState
  | .low e => e.eval s
  | .high lo hi => (hi.op.awc (hi.x.eval s) (hi.y.eval s) (lo.eval s).c).2

private structure Regs where
  words : Vector Expr 18
  flags : Option FlagExpr

private def Regs.initial : Regs := ⟨Vector.ofFn Expr.input, none⟩
private def Regs.get (r : Regs) (n : Gpr) : Expr := r.words[n.val]

private structure Update where
  dest : Gpr
  value : Expr
  flags : Option FlagExpr := none

private def Update.effect (s : Arm.ArmState) (u : Update) : Effect :=
  ⟨u.dest, u.value.eval s, u.flags.map (FlagExpr.eval s)⟩

private def Update.apply (r : Regs) (u : Update) : Regs :=
  ⟨r.words.set u.dest.val u.value, u.flags.or r.flags⟩

private def Ins.symbolise (r : Regs) : Ins → Option Update
  | .low op d n m => some ⟨d, .lo op (r.get n) (r.get m), some (.low ⟨op, r.get n, r.get m⟩)⟩
  | .high op set d n m => do
    let some (.low c) := r.flags | none
    return ⟨d, .hi op c.op (r.get n) (r.get m) c.x c.y,
      if set then some (.high c ⟨op, r.get n, r.get m⟩) else none⟩
  | .sign d n => some ⟨d, .sign (r.get n), none⟩
  | i@(.movWide _ d _ _) => some ⟨d, .imm (LoadConstant.lcVal i.asm 0), none⟩
  | i@(.movKeep d _ _) => do
    let .imm value := r.get d | none
    return ⟨d, .imm (LoadConstant.lcVal i.asm value), none⟩
  | .mulHigh signed d n m => some ⟨d, .mulHi signed (r.get n) (r.get m), none⟩
  | .madd d n m a => some ⟨d, .madd (r.get n) (r.get m) (a.elim (.imm 0) r.get), none⟩
  | .move d n => some ⟨d, r.get n, none⟩
  | .complement d n => some ⟨d, .complement (r.get n), none⟩
  | .xor d n m => some ⟨d, .xor (r.get n) (r.get m), none⟩
  | .cset cond d => do
    let some (.high lo hi) := r.flags | none
    return ⟨d, .overflow cond hi.op lo.op hi.x hi.y lo.x lo.y, none⟩

private def Agrees (entry : Arm.ArmState) (r : Regs) (s : Arm.ArmState) : Prop :=
  (∀ k : Gpr, xreg k s = (r.get k).eval entry) ∧
    ∀ e, r.flags = some e → carry s = (e.eval entry).c ∧ overflowBit s = (e.eval entry).v

private theorem agrees_initial (s : Arm.ArmState) : Agrees s .initial s := by
  simp [Agrees, Regs.initial, Regs.get, Expr.eval]

private theorem symbolise_sound {entry s : Arm.ArmState} {r : Regs} (h : Agrees entry r s)
    {i : Ins} {e : Update} (he : i.symbolise r = some e) : i.effect s = e.effect entry := by
  cases i with
  | low op d n m | sign d n =>
    cases Option.some.inj he
    simp only [Ins.effect, Update.effect, Expr.eval, FlagExpr.eval, FlagOperands.eval,
      Option.map_some, Option.map_none, h.1]
  | high op set d n m =>
    cases hf : r.flags with
    | none => simp [Ins.symbolise, hf] at he
    | some f =>
      cases f with
      | high _ _ => simp [Ins.symbolise, hf] at he
      | low c =>
        cases set <;> (simp [Ins.symbolise, hf] at he; subst e)
        all_goals simp only [Ins.effect, Update.effect, Expr.eval, Option.map_none, Option.map_some, h.1,
          (h.2 _ hf).1, FlagExpr.eval, FlagOperands.eval, Bool.false_eq_true, ite_false, ite_true]
  | movWide neg d c i => cases Option.some.inj he; rfl
  | movKeep d c i =>
    cases hv : r.get d <;> simp [Ins.symbolise, hv] at he
    rename_i v
    subst e
    have hd := h.1 d
    rw [hv] at hd
    simp [Ins.effect, Update.effect, hd, Expr.eval]
  | mulHigh signed d n m | move d n | complement d n | xor d n m =>
    cases Option.some.inj he
    simp only [Ins.effect, Update.effect, Expr.eval, Option.map_none, h.1]
  | madd d n m a =>
    cases Option.some.inj he
    cases a <;> simp [Ins.effect, Update.effect, Expr.eval, h.1]
  | cset cond d =>
    cases hf : r.flags with
    | none => simp [Ins.symbolise, hf] at he
    | some f =>
      cases f with
      | low _ => simp [Ins.symbolise, hf] at he
      | high lo hi =>
        simp [Ins.symbolise, hf] at he
        subst e
        obtain ⟨hc, hv⟩ := h.2 _ hf
        cases cond <;> simp [Ins.effect, Update.effect, Expr.eval, OverflowCond.read, OverflowCond.test,
          hc, hv, Arm.make_pstate, FlagExpr.eval, FlagOperands.eval]

private def Keeps (s u : Arm.ArmState) : Prop :=
  (∀ f, f ≠ .PC → (∀ p, f ≠ .FLAG p) → (∀ d : Gpr, f ≠ .GPR d.bits) → Arm.r f u = Arm.r f s) ∧
    u.mem = s.mem ∧ u.program = s.program

private theorem Keeps.trans {s u v : Arm.ArmState} (h : Keeps s u) (g : Keeps u v) : Keeps s v :=
  ⟨fun f p z r => (g.1 f p z r).trans (h.1 f p z r), g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩

private theorem keep_pc (pc : BitVec 64) (s : Arm.ArmState) : Keeps s (Arm.w .PC pc s) :=
  ⟨fun _ h _ _ => Arm.r_of_w_different h, Arm.ArmState.mem_w_eq_mem .., Arm.w_program ..⟩

private theorem keeps_err {s u : Arm.ArmState} (h : Keeps s u) : Arm.r .ERR u = Arm.r .ERR s :=
  h.1 _ (by decide) (fun _ => by simp) (fun _ => by simp)

private theorem keeps_xreg {s u : Arm.ArmState} (h : Keeps s u) (n : Nat)
    (lo : 18 ≤ n) (hi : n < 32) : xreg n u = xreg n s := by
  apply h.1 _ (by simp) (fun _ => by simp)
  intro d e
  have h' := congrArg BitVec.toNat (Arm.StateField.GPR.inj e)
  have hd : d.val < 32 := by have := d.isLt; omega
  simp [Gpr.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd] at h'
  omega

private theorem effect_sound {entry s : Arm.ArmState} {r : Regs} (h : Agrees entry r s) (e : Update) :
    let u := (e.effect entry).step s
    Keeps s u ∧ Agrees entry (e.apply r) u ∧ Arm.r .PC u = Arm.r .PC s + 4 := by
  have noAlias (k : Gpr) (q : k.val ≠ e.dest.val) : k.bits ≠ e.dest.bits := by
    intro same
    have hn := congrArg BitVec.toNat same
    have hk : k.val < 32 := by have := k.isLt; omega
    have hd : e.dest.val < 32 := by have := e.dest.isLt; omega
    exact q (by simpa [Gpr.bits, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd] using hn)
  have rd (t : Arm.ArmState) (k : Gpr) (prior : xreg k t = xreg k s) :
      xreg k (Arm.w (.GPR e.dest.bits) (e.value.eval entry) t) = ((e.apply r).get k).eval entry := by
    by_cases q : k.val = e.dest.val
    · have eq : k = e.dest := Fin.ext q
      subst k
      simp [Update.apply, Regs.get, xreg, Gpr.bits, Arm.r_of_w_same]
    · have hn : (.GPR k.bits : Arm.StateField) ≠ .GPR e.dest.bits := fun eq => noAlias k q (Arm.StateField.GPR.inj eq)
      change Arm.r (.GPR k.bits) (Arm.w (.GPR e.dest.bits) (e.value.eval entry) t) = _
      rw [Arm.r_of_w_different hn]
      change xreg k t = _
      rw [prior, h.1]
      simp [Update.apply, Regs.get, Ne.symm q]
  cases hf : e.flags with
  | none =>
    let t := Arm.w .PC (Arm.r .PC s + 4) s
    let u := Arm.w (.GPR e.dest.bits) (e.value.eval entry) t
    change Keeps s ((e.effect entry).step s) ∧ Agrees entry (e.apply r) ((e.effect entry).step s) ∧
      _
    have eq : (e.effect entry).step s = u := by simp [u, t, Update.effect, Effect.step, hf]
    rw [eq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨fun k => rd t k ?_, ?_⟩, ?_⟩
    · intro f hp _ hn
      simp only [u, t, Arm.r_of_w_different (hn e.dest), Arm.r_of_w_different hp]
    · simp [u, t, Arm.ArmState.mem_w_eq_mem]
    · simp [u, t, Arm.w_program]
    · exact r_gpr_w_pc k.bits _ _
    · intro f h'
      have hc : r.flags = some f := by simpa [Update.apply, hf] using h'
      simpa [u, t, carry, overflowBit, Arm.r_of_w_different] using h.2 f hc
    · simp [u, t, Arm.r_of_w_different, Arm.r_of_w_same]
  | some f =>
    let t := Arm.write_pstate (f.eval entry) (Arm.w .PC (Arm.r .PC s + 4) s)
    let u := Arm.w (.GPR e.dest.bits) (e.value.eval entry) t
    change Keeps s ((e.effect entry).step s) ∧ Agrees entry (e.apply r) ((e.effect entry).step s) ∧ _
    have eq : (e.effect entry).step s = u := by simp [u, t, Update.effect, Effect.step, hf]
    rw [eq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨fun k => rd t k ?_, ?_⟩, ?_⟩
    · intro fld hp hflag hg
      simp [u, t, Arm.write_pstate, Arm.r_of_w_different, hp, hflag, hg]
    · simp [u, t, Arm.write_pstate, Arm.ArmState.mem_w_eq_mem]
    · simp [u, t, Arm.write_pstate, Arm.w_program]
    · simp [t, xreg, Arm.write_pstate, Arm.r_of_w_different]
    · intro g hx
      obtain rfl : f = g := by simpa [Update.apply, hf] using hx
      simp [u, t, carry, overflowBit, Arm.write_pstate, Arm.r_of_w_different, Arm.r_of_w_same]
    · simp [u, t, Arm.write_pstate, Arm.r_of_w_different, Arm.r_of_w_same]

private theorem Ins.hooked (i : Ins) : i.asm.hooked = false := by cases i <;> rfl

private def advance (r : Regs) (ln : Line) : Option Regs := do
  let .ins i none := ln | none
  let op ← Ins.decode i
  let e ← op.val.symbolise r
  pure (e.apply r)

private def symbolise (r : Regs) : List Line → Option (Pair × Expr)
  | [] => none
  | ln :: rest =>
    if ln = .ins .ret then
      if rest.isEmpty then some (⟨r.get 1, r.get 0⟩, r.get 2) else none
    else do symbolise (← advance r ln) rest

structure Machine (fa : FnAsm) where
  label : Option Lbl
  code : List Line
  outputs : Pair × Expr
  bin : FnBin
  offsets : Std.HashMap Lbl Nat
  layout : fa.layout = .ok bin
  labels : labelOffsets fa.lines = .ok offsets
  lines : fa.lines.toList = label.toList.map Line.label ++ code
  relocs : bin.relocs = []
  traps : bin.traps = []
  symbolic : symbolise Regs.initial code = some outputs

def Machine.out {fa : FnAsm} (a : Machine fa) : Pair := a.outputs.1
def Machine.extra {fa : FnAsm} (a : Machine fa) : Expr := a.outputs.2

def checkMachine (fa : FnAsm) : Option (Machine fa) :=
  let (l, code) := match fa.lines.toList with
    | .label l :: rest => (some l, rest)
    | rest => (none, rest)
  if hs : fa.lines.toList = l.toList.map Line.label ++ code then
    match he : symbolise Regs.initial code with
    | none => none
    | some out =>
      match hb : fa.layout, hl : labelOffsets fa.lines with
      | .ok bin, .ok labels =>
        if h : bin.relocs = [] ∧ bin.traps = [] then
          some ⟨l, code, out, bin, labels, hb, hl, hs, h.1, h.2, he⟩
        else none
      | _, _ => none
  else none

private theorem retStep {fa : FnAsm} (a : Machine fa)
    {X : ExtSem} {H : ArmHooks} {base : BitVec 64} {s : Arm.ArmState} {j : Nat}
    (fit : 4 * a.bin.words.size ≤ 2 ^ 64) (line : fa.lines.toList[j]? = some (.ins .ret))
    (prog : s.program = a.bin.program base)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (err : Arm.r .ERR s = .None) : ArmStepX X H fa s = Arm.w .PC (xreg 30 s) s := by
  obtain ⟨i, hi, hs⟩ := armStepX_ins (X := X) (H := H) a.layout a.labels fit line rfl prog pc err
  obtain ⟨i', he, he'⟩ := exec_ret ⟨lineOffset fa.lines.toList j, (a.offsets[·]?)⟩ s
  rw [hi] at he
  cases he
  exact hs.trans he'

private theorem advance_sound {fa : FnAsm} (a : Machine fa)
    {X : ExtSem} {H : ArmHooks} {base : BitVec 64} {s entry : Arm.ArmState} {j : Nat}
    (fit : 4 * a.bin.words.size ≤ 2 ^ 64) {ln : Line} (line : fa.lines.toList[j]? = some ln)
    (prog : s.program = a.bin.program base)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (err : Arm.r .ERR s = .None) {r r' : Regs} (hs : Agrees entry r s)
    (h : advance r ln = some r') :
    let u := ArmStepX X H fa s
    Keeps s u ∧ Agrees entry r' u ∧ Arm.r .PC u = Arm.r .PC s + 4 ∧ ln.size = 4 := by
  cases ln with
  | ins i t =>
    cases t with
    | some _ => cases h
    | none =>
      simp only [advance, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨⟨op, rfl⟩, _, e, he, rfl⟩ := h
      obtain ⟨ai, hi, run⟩ := armStepX_ins (X := X) (H := H) a.layout a.labels fit line
        op.hooked prog pc err
      obtain ⟨ai', hi', step⟩ := op.exec ⟨lineOffset fa.lines.toList j, (a.offsets[·]?)⟩ s
      rw [hi] at hi'
      cases hi'
      dsimp only
      rw [run, step, symbolise_sound hs he]
      obtain ⟨hk, ha, hp⟩ := effect_sound hs e
      exact ⟨hk, ha, hp, rfl⟩
  | word _ _ | data _ | label _ => cases h

private theorem steps {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base : BitVec 64} {entry : Arm.ArmState} (fit : 4 * a.bin.words.size ≤ 2 ^ 64)
    (code : List Line) {before : List Line} (lines : fa.lines.toList = before ++ code)
    {r : Regs} {s : Arm.ArmState} (agree : Agrees entry r s)
    (prog : s.program = a.bin.program base) (err : Arm.r .ERR s = .None)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList before.length))
    (h : symbolise r code = some a.outputs) :
    let final := runX (ArmStepX X H fa) code.length s
    Keeps s final ∧ Arm.r .PC final = xreg 30 s ∧
      xreg 1 final = a.out.hi.eval entry ∧ xreg 0 final = a.out.lo.eval entry ∧
      xreg 2 final = a.extra.eval entry := by
  induction code generalizing before s r with
  | nil => cases h
  | cons ln rest ih =>
    have atLine : fa.lines.toList[before.length]? = some ln := by
      rw [lines, List.getElem?_append_right (by omega)]
      simp
    by_cases ret : ln = .ins .ret
    · subst ln
      cases rest with
      | cons _ _ => simp [symbolise] at h
      | nil =>
        have hh : (Pair.mk (r.get 1) (r.get 0), r.get 2) = a.outputs := by simpa [symbolise] using h
        let t := ArmStepX X H fa s
        change Keeps s t ∧ Arm.r .PC t = xreg 30 s ∧ xreg 1 t = _ ∧ xreg 0 t = _ ∧ xreg 2 t = _
        simp only [t, Machine.out, Machine.extra, ← hh]
        rw [retStep (X := X) (H := H) a fit atLine prog pc err]
        refine ⟨keep_pc _ _, Arm.r_of_w_same, ?_, ?_, ?_⟩
        · exact (r_gpr_w_pc (BitVec.ofNat 5 1) _ _).trans (agree.1 1)
        · exact (r_gpr_w_pc (BitVec.ofNat 5 0) _ _).trans (agree.1 0)
        · exact (r_gpr_w_pc (BitVec.ofNat 5 2) _ _).trans (agree.1 2)
    · cases hstep : advance r ln with
      | none => simp [symbolise, ret, hstep] at h
      | some r' =>
        obtain ⟨hk, ha, hu, hsize⟩ := advance_sound (X := X) (H := H) a fit atLine prog pc err agree hstep
        let u := ArmStepX X H fa s
        have lines' : fa.lines.toList = (before ++ [ln]) ++ rest := by simpa using lines
        have pc' : Arm.r .PC u = base + BitVec.ofNat 64
            (lineOffset fa.lines.toList (before ++ [ln]).length) := by
          rw [show (before ++ [ln]).length = before.length + 1 by simp,
            lineOffset_succ _ _ _ atLine, hsize, BitVec.ofNat_add]
          rw [hu, pc, BitVec.add_assoc]
          rfl
        obtain ⟨ok, exit, hi, lo, extra⟩ := ih (before := before ++ [ln]) (s := u) (r := r') lines'
          ha (hk.2.2.trans prog) ((keeps_err hk).trans err) pc' (by simpa [symbolise, ret, hstep] using h)
        exact ⟨hk.trans ok, exit.trans (keeps_xreg hk 30 (by decide) (by decide)), hi, lo, extra⟩

theorem Machine.run_with_extra {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry a.bin base ra s) :
    let final := runX (ArmStepX X H fa) a.code.length s
    ArmRet ra s final ∧ xreg 1 final = a.out.hi.eval s ∧ xreg 0 final = a.out.lo.eval s ∧
      xreg 2 final = a.extra.eval s ∧ final.mem = s.mem ∧ final.program = s.program := by
  have fit : 4 * a.bin.words.size ≤ 2 ^ 64 := by have := entry.fits; omega
  have hpc : Arm.r .PC s = base + BitVec.ofNat 64
      (lineOffset fa.lines.toList (a.label.toList.map Line.label).length) := by
    rw [entry.pc, a.lines]
    cases a.label <;> simp [lineOffset, Line.size]
  obtain ⟨hk, hexit, hhi, hlo, extra⟩ := steps (X := X) (H := H) a fit a.code a.lines (agrees_initial s)
    entry.program entry.err hpc a.symbolic
  refine ⟨⟨hexit.trans entry.lr, (keeps_err hk).trans entry.err, ?_, ?_, ?_⟩,
    hhi, hlo, extra, hk.2.1, hk.2.2⟩
  · exact keeps_xreg hk 31 (by decide) (by decide)
  · intro n hn
    simp [calleeSavedX] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    exact keeps_xreg hk _ (by omega) (by omega)
  · intro n _ _
    exact congrArg (BitVec.setWidth 64) (hk.1 _ (by simp) (fun _ => by simp) (fun _ => by simp))

theorem Machine.run {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry a.bin base ra s) :
    let final := runX (ArmStepX X H fa) a.code.length s
    ArmRet ra s final ∧ xreg 1 final = a.out.hi.eval s ∧ xreg 0 final = a.out.lo.eval s ∧
      final.mem = s.mem ∧ final.program = s.program := by
  obtain ⟨ret, hi, lo, _, mem, prog⟩ := a.run_with_extra (X := X) (H := H) entry
  exact ⟨ret, hi, lo, mem, prog⟩

end E2E.I128Arith
