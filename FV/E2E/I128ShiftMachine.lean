import FV.E2E.I128ShiftInstr
import FV.E2E.RegLevelMachine
import FV.E2E.RegLevelPush

/-!
# Straight-line artifact checker for variable shifts and rotates

Symbolic words start as the actual incoming registers. CSEL uses the latest checked TST,
not an assumed entry flag. Only caller-saved GP registers can be written, and no memory
operations, labels within the body, hooks, or traps are admitted.
-/

namespace E2E.I128Shift

open Backend Backend.Proof

private theorem Ins.hooked (i : Ins) : i.asm.hooked = false := by cases i <;> rfl

private structure Regs where
  words : Vector Expr 18
  test : Option Expr

private def Regs.initial : Regs := ⟨Vector.ofFn Expr.input, none⟩

private def Regs.get (r : Regs) (n : Gpr) : Expr := r.words[n.val]
private def Regs.src (r : Regs) (n : Src) : Expr := n.elim .zero r.get

private def Ins.symbolise (r : Regs) : Ins → Option (Effect Expr)
  | .shift op w d n m => some (.write d (.shift op w (r.get n) (r.get m)))
  | .fixed op d n => some (.write d (.fixed op (r.get n)))
  | .mask m d n => some (.write d (.mask m (r.get n)))
  | .extend op d n => some (.write d (.extend op (r.get n)))
  | .compl d n => some (.write d (.compl (r.get n)))
  | .bor w d n m => some (.write d (.bor w (r.get n) (r.get m)))
  | .ror w d n m => some (.write d (.ror w (r.get n) (r.get m)))
  | .sub w d n m => some (.write d (.sub w (r.src n) (r.get m)))
  | .subWidth m d n => some (.write d (.subWidth m (r.get n)))
  | .c128 d => some (.write d .c128)
  | .test6 n => some (.test6 (r.get n))
  | .select d n m => do
    let t ← r.test
    return .write d (.select t (r.src n) (r.src m))

private def Effect.value (s : Arm.ArmState) : Effect Expr → Effect (BitVec 64)
  | .write d v => .write d (v.eval s)
  | .test6 t => .test6 (t.eval s)

private def Effect.update (r : Regs) : Effect Expr → Regs
  | .write d v => { r with words := r.words.set d.val v }
  | .test6 t => { r with test := some t }

private def Agrees (entry : Arm.ArmState) (r : Regs) (s : Arm.ArmState) : Prop :=
  (∀ k : Gpr, xreg k s = (r.get k).eval entry) ∧
  (∀ t, r.test = some t → neqFlag s = (t.eval entry).getLsbD 6)

private theorem agrees_initial (s : Arm.ArmState) : Agrees s .initial s := by
  constructor
  · intro k
    simp [Regs.initial, Regs.get, Expr.eval]
  · simp [Regs.initial]

private theorem agrees_src {entry s : Arm.ArmState} {r : Regs} (h : Agrees entry r s) (k : Src) :
    k.eval s = (r.src k).eval entry := by
  cases k with | none => rfl | some k => exact h.1 k

private theorem symbolise_sound {entry s : Arm.ArmState} {r : Regs} (h : Agrees entry r s)
    {i : Ins} {e : Effect Expr} (he : i.symbolise r = some e) : i.effect s = e.value entry := by
  cases i with
  | select d n m =>
    cases ht : r.test with
    | none => simp [Ins.symbolise, ht] at he
    | some t =>
      obtain rfl : Effect.write d (.select t (r.src n) (r.src m)) = e := by
        simpa [Ins.symbolise, ht] using he
      simp [Ins.effect, Effect.value, Expr.eval, h.2 t ht, agrees_src h]
  | sub _ _ n _ =>
    cases Option.some.inj he
    simp only [Ins.effect, Effect.value, Expr.eval, h.1, agrees_src h n]
  | c128 _ => cases Option.some.inj he; rfl
  | shift _ _ _ _ _ | fixed _ _ _ | mask _ _ _ | extend _ _ _ | compl _ _
  | bor _ _ _ _ | ror _ _ _ _ | subWidth _ _ _ | test6 _ =>
    cases Option.some.inj he
    simp only [Ins.effect, Effect.value, Expr.eval, h.1]

private def Keeps (s u : Arm.ArmState) : Prop :=
  (∀ f, f ≠ .PC → (∀ p, f ≠ .FLAG p) → (∀ d : Gpr, f ≠ .GPR (BitVec.ofNat 5 d.val)) →
    Arm.r f u = Arm.r f s) ∧ u.mem = s.mem ∧ u.program = s.program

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
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd] at h'
  omega

private theorem test_bit (a : BitVec 64) :
    (Arm.zero_flag_spec (a &&& 64#64) == 0#1) = a.getLsbD 6 := by
  have hm : a &&& 64#64 = if a.getLsbD 6 then 64 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    change (a &&& BitVec.twoPow 64 6).getLsbD i =
      (if a.getLsbD 6 then BitVec.twoPow 64 6 else 0).getLsbD i
    by_cases e : i = 6
    · subst i
      rw [BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
      cases a.getLsbD 6 <;> rfl
    · have h : (BitVec.twoPow 64 6).getLsbD i = false := by
        simp only [BitVec.getLsbD_twoPow, Ne.symm e, decide_false, Bool.and_false]
      rw [BitVec.getLsbD_and, h, Bool.and_false]
      cases a.getLsbD 6
      · exact BitVec.getLsbD_zero.symm
      · exact h.symm
  rw [hm]
  cases a.getLsbD 6 <;> decide

private theorem effect_sound {entry s : Arm.ArmState} {r : Regs} (h : Agrees entry r s)
    (e : Effect Expr) :
    let u := (e.value entry).step s
    Keeps s u ∧ Agrees entry (e.update r) u ∧ Arm.r .PC u = Arm.r .PC s + 4 := by
  cases e with
  | write d v =>
    let t := v.eval entry
    let D := BitVec.ofNat 5 d.val
    let u := Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR D) t s)
    change Keeps s u ∧ Agrees entry _ u ∧ Arm.r .PC u = Arm.r .PC s + 4
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, Arm.r_of_w_same⟩
    · intro f pc _ hr
      exact (Arm.r_of_w_different pc).trans (Arm.r_of_w_different (hr d))
    · simp [u, Arm.ArmState.mem_w_eq_mem]
    · simp [u, Arm.w_program]
    · intro k
      by_cases q : k.val = d.val
      · obtain rfl := Fin.ext q
        simp [u, D, t, xreg, Effect.update, Regs.get, Arm.r_of_w_different, Arm.r_of_w_same]
      · have ne : BitVec.ofNat 5 k.val ≠ D := by
          intro eq
          have eq' := congrArg BitVec.toNat eq
          have hk : k.val < 32 := by have := k.isLt; omega
          have hd : d.val < 32 := by have := d.isLt; omega
          simp [D, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd] at eq'
          exact q eq'
        have g := h.1 k
        simpa [u, xreg, Effect.update, Regs.get, Vector.getElem_set, Ne.symm q, ne,
          Arm.r_of_w_different] using g
    · intro z hz
      simpa [u, neqFlag, Arm.r_of_w_different] using h.2 z hz
  | test6 t =>
    simp only [Effect.value, Effect.step]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro f pc hz _
      simp [Arm.write_pstate, Arm.r_of_w_different, pc, hz]
    · simp [Arm.write_pstate, Arm.ArmState.mem_w_eq_mem]
    · simp [Arm.write_pstate, Arm.w_program]
    · intro k
      simpa [Arm.write_pstate, Effect.update, Regs.get, xreg, Arm.r_of_w_different] using h.1 k
    · intro z hz
      obtain rfl : t = z := Option.some.inj hz
      simp [neqFlag, Arm.write_pstate, Arm.DPI.update_logical_imm_pstate, Arm.make_pstate,
        Arm.r_of_w_different, Arm.r_of_w_same, test_bit]
    · simp [Arm.write_pstate, Arm.r_of_w_different, Arm.r_of_w_same]

private def advance (r : Regs) (ln : Line) : Option Regs := do
  let .ins i none := ln | none
  let d ← Ins.decode i
  let e ← d.val.symbolise r
  pure (e.update r)

structure Outputs where
  hi : Expr
  lo : Expr
  deriving DecidableEq

private def symbolise (r : Regs) : List Line → Option Outputs
  | [] => none
  | ln :: rest =>
    if ln = .ins .ret then
      if rest.isEmpty then some ⟨r.get 1, r.get 0⟩ else none
    else do symbolise (← advance r ln) rest

structure Machine (fa : FnAsm) where
  label : Option Lbl
  code : List Line
  out : Outputs
  bin : FnBin
  offsets : Std.HashMap Lbl Nat
  layout : fa.layout = .ok bin
  labels : labelOffsets fa.lines = .ok offsets
  lines : fa.lines.toList = label.toList.map Line.label ++ code
  relocs : bin.relocs = []
  traps : bin.traps = []
  symbolic : symbolise Regs.initial code = some out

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
    (h : symbolise r code = some a.out) :
    let final := runX (ArmStepX X H fa) code.length s
    Keeps s final ∧ Arm.r .PC final = xreg 30 s ∧
      xreg 1 final = a.out.hi.eval entry ∧ xreg 0 final = a.out.lo.eval entry := by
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
        have hh : Outputs.mk (r.get 1) (r.get 0) = a.out := by simpa [symbolise] using h
        let t := ArmStepX X H fa s
        change Keeps s t ∧ Arm.r .PC t = xreg 30 s ∧ xreg 1 t = _ ∧ xreg 0 t = _
        dsimp only [t]
        rw [retStep (X := X) (H := H) a fit atLine prog pc err, ← hh]
        refine ⟨keep_pc _ _, Arm.r_of_w_same, ?_, ?_⟩
        · exact (r_gpr_w_pc (BitVec.ofNat 5 1) _ _).trans (agree.1 1)
        · exact (r_gpr_w_pc (BitVec.ofNat 5 0) _ _).trans (agree.1 0)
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
        obtain ⟨ok, exit, hi, lo⟩ := ih (before := before ++ [ln]) (s := u) (r := r') lines'
          ha (hk.2.2.trans prog) ((keeps_err hk).trans err) pc' (by simpa [symbolise, ret, hstep] using h)
        exact ⟨hk.trans ok, exit.trans (keeps_xreg hk 30 (by decide) (by decide)), hi, lo⟩

theorem Machine.run {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry a.bin base ra s) :
    let final := runX (ArmStepX X H fa) a.code.length s
    ArmRet ra s final ∧ xreg 1 final = a.out.hi.eval s ∧ xreg 0 final = a.out.lo.eval s ∧
      final.mem = s.mem ∧ final.program = s.program := by
  have fit : 4 * a.bin.words.size ≤ 2 ^ 64 := by have := entry.fits; omega
  have hpc : Arm.r .PC s = base + BitVec.ofNat 64
      (lineOffset fa.lines.toList (a.label.toList.map Line.label).length) := by
    rw [entry.pc, a.lines]
    cases a.label <;> simp [lineOffset, Line.size]
  obtain ⟨hk, hexit, hhi, hlo⟩ := steps (X := X) (H := H) a fit a.code a.lines (agrees_initial s)
    entry.program entry.err hpc a.symbolic
  refine ⟨⟨hexit.trans entry.lr, (keeps_err hk).trans entry.err, ?_, ?_, ?_⟩,
    hhi, hlo, hk.2.1, hk.2.2⟩
  · exact keeps_xreg hk 31 (by decide) (by decide)
  · intro n hn
    simp [calleeSavedX] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    exact keeps_xreg hk _ (by omega) (by omega)
  · intro n _ _
    exact congrArg (BitVec.setWidth 64) (hk.1 _ (by simp) (fun _ => by simp) (fun _ => by simp))

end E2E.I128Shift
