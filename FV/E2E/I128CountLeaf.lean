import FV.E2E.I128CountSource
import FV.E2E.I128CountOps
import FV.E2E.RegLevelMachine
import FV.E2E.RegLevelPush

/-!
# Admission for native i128 count leaves

Symbolically execute the actual emitted register-only assembly. Check the resulting
low expression and zero high word against the original CLIF count. Register renaming and
schedule changes are accepted when they preserve the checked expressions.
-/

namespace E2E.I128Count

open Backend Backend.Proof

private def advance (r : Regs) (ln : Line) : Option Regs := do
  let .ins i none := ln | none
  let d ← Instr.decode i
  let e ← d.val.symbolise r
  pure (r.set d.val.dest.val (some e))

private def finish (r : Regs) : Option Expr :=
  if r[1] = some .zero then r[0] else none

private def symbolise (r : Regs) : List Line → Option Expr
  | [] => none
  | ln :: rest =>
    if ln = .ins .ret then
      if rest.isEmpty then finish r else none
    else do symbolise (← advance r ln) rest

structure Machine (fa : FnAsm) where
  label : Option Lbl
  code : List Line
  expr : Expr
  bin : FnBin
  offsets : Std.HashMap Lbl Nat
  layout : fa.layout = .ok bin
  labels : labelOffsets fa.lines = .ok offsets
  lines : fa.lines.toList = label.toList.map Line.label ++ code
  relocs : bin.relocs = []
  traps : bin.traps = []
  symbolic : symbolise Regs.initial code = some expr

private def checkMachine (fa : FnAsm) : Option (Machine fa) :=
  let (l, code) := match fa.lines.toList with
    | .label l :: rest => (some l, rest)
    | rest => (none, rest)
  if hs : fa.lines.toList = l.toList.map Line.label ++ code then
    match he : symbolise Regs.initial code with
    | none => none
    | some expr =>
      match hb : fa.layout, hl : labelOffsets fa.lines with
      | .ok bin, .ok labels =>
        if h : bin.relocs = [] ∧ bin.traps = [] then
          some ⟨l, code, expr, bin, labels, hb, hl, hs, h.1, h.2, he⟩
        else none
      | _, _ => none
  else none

private def Keeps (s u : Arm.ArmState) : Prop :=
  (∀ f, f ≠ .PC → (∀ d : Gpr, f ≠ .GPR (BitVec.ofNat 5 d.val)) → Arm.r f u = Arm.r f s) ∧
    u.mem = s.mem ∧ u.program = s.program

private theorem Keeps.trans {s u v : Arm.ArmState} (h : Keeps s u) (g : Keeps u v) : Keeps s v :=
  ⟨fun f p r => (g.1 f p r).trans (h.1 f p r), g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩

private theorem keep_pc (pc : BitVec 64) (s : Arm.ArmState) : Keeps s (Arm.w .PC pc s) :=
  ⟨fun _ h _ => Arm.r_of_w_different h, Arm.ArmState.mem_w_eq_mem .., Arm.w_program ..⟩

private theorem keep_write (d : Gpr) (v : BitVec 64) (s : Arm.ArmState) : Keeps s (writeNext d v s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hp hd
    change Arm.r f (Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR (BitVec.ofNat 5 d.val)) v s)) = _
    rw [Arm.r_of_w_different hp, Arm.r_of_w_different (hd d)]
  · simp only [writeNext, Arm.ArmState.mem_w_eq_mem]
  · simp only [writeNext, Arm.w_program]

private theorem keeps_err {s u : Arm.ArmState} (h : Keeps s u) : Arm.r .ERR u = Arm.r .ERR s :=
  h.1 _ (by decide) (fun _ => by simp)

private theorem keeps_xreg {s u : Arm.ArmState} (h : Keeps s u) (n : Nat)
    (lo : 18 ≤ n) (hi : n < 32) : xreg n u = xreg n s := by
  apply h.1 _ (by simp)
  intro d e
  have h' := congrArg BitVec.toNat (Arm.StateField.GPR.inj e)
  have hd : d.val < 32 := by have := d.isLt; omega
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd] at h'
  omega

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
      rw [run, step]
      exact ⟨keep_write _ _ _, hs.write _ (Instr.eval_symbolise hs he), Arm.r_of_w_same, rfl⟩
  | word _ _ | data _ | label _ => cases h

private theorem steps {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base : BitVec 64} {entry : Arm.ArmState} (fit : 4 * a.bin.words.size ≤ 2 ^ 64)
    (code : List Line) {before : List Line} (lines : fa.lines.toList = before ++ code)
    {r : Regs} {s : Arm.ArmState} (agree : Agrees entry r s)
    (prog : s.program = a.bin.program base) (err : Arm.r .ERR s = .None)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList before.length))
    (h : symbolise r code = some a.expr) :
    let final := runX (ArmStepX X H fa) code.length s
    Keeps s final ∧ Arm.r .PC final = xreg 30 s ∧ xreg 1 final = 0 ∧
      xreg 0 final = a.expr.eval entry := by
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
        have hh : finish r = some a.expr := by simpa [symbolise] using h
        unfold finish at hh
        split at hh
        · rename_i hi
          let t := ArmStepX X H fa s
          change Keeps s t ∧ Arm.r .PC t = xreg 30 s ∧ xreg 1 t = 0 ∧ xreg 0 t = _
          dsimp only [t]
          rw [retStep (X := X) (H := H) a fit atLine prog pc err]
          refine ⟨keep_pc _ _, Arm.r_of_w_same, ?_, ?_⟩
          · exact (r_gpr_w_pc (BitVec.ofNat 5 1) _ _).trans (agree 1 _ hi)
          · exact (r_gpr_w_pc (BitVec.ofNat 5 0) _ _).trans (agree 0 _ hh)
        · cases hh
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
          ha (hk.2.2.trans prog) ((keeps_err hk).trans err) pc'
          (by simpa [symbolise, ret, hstep] using h)
        exact ⟨hk.trans ok, exit.trans (keeps_xreg hk 30 (by decide) (by decide)), hi, lo⟩

private theorem Machine.run {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry a.bin base ra s) :
    let final := runX (ArmStepX X H fa) a.code.length s
    ArmRet ra s final ∧ xreg 1 final = 0 ∧ xreg 0 final = a.expr.eval s ∧
      final.mem = s.mem ∧ final.program = s.program := by
  have fit : 4 * a.bin.words.size ≤ 2 ^ 64 := by have := entry.fits; omega
  have hpc : Arm.r .PC s = base + BitVec.ofNat 64
      (lineOffset fa.lines.toList (a.label.toList.map Line.label).length) := by
    rw [entry.pc, a.lines]
    cases a.label <;> simp [lineOffset, Line.size]
  obtain ⟨hk, hexit, hhi, hlo⟩ := steps (X := X) (H := H) a fit a.code a.lines (Agrees.initial s)
    entry.program entry.err hpc a.symbolic
  refine ⟨⟨hexit.trans entry.lr, (keeps_err hk).trans entry.err, ?_, ?_, ?_⟩,
    hhi, hlo, hk.2.1, hk.2.2⟩
  · exact keeps_xreg hk 31 (by decide) (by decide)
  · intro n hn
    simp [calleeSavedX] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    exact keeps_xreg hk _ (by omega) (by omega)
  · intro n _ _
    exact congrArg (BitVec.setWidth 64) (hk.1 _ (by simp) (fun _ => by simp))

private def Kind.expected (k : Kind) : Expr :=
  let (first, second) := match k with
    | .leading => (Expr.high, Expr.low)
    | .trailing => (Expr.rev .low, Expr.rev .high)
  let lead := Expr.clz first
  .madd (.clz second) (.shr6 lead) lead

private theorem expected_holds (k : Kind) (s : Arm.ArmState) :
    0#64 ++ k.expected.eval s = (result k s).bits := by
  cases k
  · exact leading_pair _ _
  · exact trailing_pair _ _

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  spec : machine.expr = source.kind.expected

/-- Check the original source and the actual emitted count artifact. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : machine.expr = source.kind.expected then some ⟨source, machine, h⟩ else none

/-- Under the ABI entry contract, the admitted machine code and the original CLIF
return the same i128 value and preserve observable memory. -/
theorem backend_correct_i128_count_leaf {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f [argument s] cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) a.machine.code.length s
    Clif.runLoop env p (fuel + 2) cs = .returned [⟨.i128, xreg 1 final ++ xreg 0 final⟩] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  have src := a.source.run entered env p fuel
  obtain ⟨ret, hi, lo, mem, program⟩ := a.machine.run (X := X) (H := H) entry
  have bits : xreg 1 (runX (ArmStepX X H fa) a.machine.code.length s) ++
      xreg 0 (runX (ArmStepX X H fa) a.machine.code.length s) = (result a.source.kind s).bits := by
    rw [hi, lo, a.spec]
    exact expected_holds _ _
  have value := congrArg (fun b : BitVec 128 => (⟨.i128, b⟩ : Clif.Val)) bits
  rw [value]
  refine ⟨src, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128Count
