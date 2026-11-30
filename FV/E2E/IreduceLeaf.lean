import FV.Backend.Lowering.StockI128
import FV.E2E.RegLevelMachine
import FV.E2E.RegLevelPush

/-!
# Checking the emitted code of an i128 reduction leaf

The leaf only forwards the low word of an incoming integer pair to the result register.
Check the original CLIF, its ABI, and the actual emitted assembly and layout directly. This
checks the result of either native or legalized lowering, without replaying register allocation.
-/

namespace E2E.IreduceLeaf

open Backend Backend.Proof

inductive Width where
  | i8 | i16 | i32 | i64

def Width.ty : Width → Clif.Ty
  | .i8 => .i8
  | .i16 => .i16
  | .i32 => .i32
  | .i64 => .i64

private def Width.ofTy : Clif.Ty → Option Width
  | .i8 => some .i8
  | .i16 => some .i16
  | .i32 => some .i32
  | .i64 => some .i64
  | _ => none

private theorem Width.le64 (w : Width) : w.ty.width ≤ 64 := by cases w <;> decide

structure Source (f : Clif.Function) where
  width : Width
  input : Clif.ValueId
  output : Clif.ValueId
  block : Clif.Block
  blocks : f.blocks = [block]
  params : block.params = [(input, .i128)]
  inst : block.body = [⟨[output], .ireduce width.ty input⟩]
  term : block.term = .ret [output]
  slots : f.slots = []
  signature : f.sig.params = [{ ty := .i128 }] ∧ f.sig.returns = [{ ty := width.ty }]

/-- Recognize a leaf implementing exactly one reduction of its sole ABI pair. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(input, .i128)] := b.params | none
  let [⟨[output], .ireduce ty _⟩] := b.body | none
  let w ← Width.ofTy ty
  if h : f.blocks = [b] ∧ b.params = [(input, .i128)] ∧
      b.body = [⟨[output], .ireduce w.ty input⟩] ∧ b.term = .ret [output] ∧ f.slots = [] ∧
      f.sig.params = [{ ty := .i128 }] ∧ f.sig.returns = [{ ty := w.ty }] then
    let ⟨hb, hp, hi, ht, hs, ha, hr⟩ := h
    some ⟨w, input, output, b, hb, hp, hi, ht, hs, ha, hr⟩
  else none

/-- The single pair argument is passed low word first, and the scalar result uses `x0`.
This is the native ABI, which is also the location of these values after legalization. -/
theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok ([[ (.reg (.x 0), 8), (.reg (.x 1), 8)]], 0) ∧
    Stock.retLocs128 f.sig = .ok [[.x 0]] := by
  obtain ⟨w, _, _, _, _, _, _, _, _, ha, hr⟩ := a
  constructor
  · unfold Stock.sigArgLocs128
    rw [ha]
    rfl
  · unfold Stock.retLocs128 sigRets
    rw [hr, ha]
    cases w <;> rfl

/-- The `x0`/`x1` pair at entry, interpreted as a single CLIF argument. -/
def argument (s : Arm.ArmState) : Clif.Val := ⟨.i128, xreg 1 s ++ xreg 0 s⟩

def reduced (w : Width) (s : Arm.ArmState) : Clif.Val :=
  ⟨w.ty, Clif.Sem.ireduce w.ty.width (argument s).bits⟩

private theorem source_return {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f [argument s] cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 2) cs = .returned [reduced a.width s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = Clif.Regs.empty.set a.input (argument s) :=
    (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [a.width.ty] := by
    rw [entered.func, a.signature.2]; rfl
  let next : Clif.State := { cs with frame := { cs.frame with
    regs := cs.frame.regs.set a.output (reduced a.width s), body := [] } }
  have first : Clif.step env p cs = .next next := by
    have narrow : a.width.ty.width < Clif.Ty.i128.width := by
      change a.width.ty.width < 128
      have := a.width.le64
      omega
    simp [Clif.step, hbody, a.inst, Clif.evalInst, Clif.Frame.get, regs, Clif.Res.ofOption,
      bind, Clif.Res.bind, Clif.Res.check, pure, argument, narrow, Clif.continueWith,
      Clif.Regs.setMany, next, reduced]
  have second : Clif.step env p next = .done [reduced a.width s] cs.mem.leave := by
    simp [next, Clif.step, hterm, a.term, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
      Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
      reduced, hs, entered.callers, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  rw [show fuel + 2 = (fuel + 1) + 1 from rfl, Clif.runLoop_succ, first]
  exact (Clif.runLoop_succ env p fuel next).trans (by rw [second])

private def selfOrr : Insn := .aluRRR .orr true (.x 0) (.x 0) (.x 0)

private def body (copy : Bool) : List Line :=
  if copy then [.ins selfOrr, .ins .ret] else [.ins .ret]

structure Machine (fa : FnAsm) where
  label : Option Lbl
  copy : Bool
  bin : FnBin
  labels : Std.HashMap Lbl Nat
  layout : fa.layout = .ok bin
  offsets : labelOffsets fa.lines = .ok labels
  lines : fa.lines.toList = (label.toList.map Line.label) ++ body copy
  relocs : bin.relocs = []
  traps : bin.traps = []

private def checkMachine (fa : FnAsm) : Option (Machine fa) :=
  let (label, rest) := match fa.lines.toList with
    | .label l :: xs => (some l, xs)
    | xs => (none, xs)
  let copy := rest matches [_, _]
  if hs : fa.lines.toList = (label.toList.map Line.label) ++ body copy then
    match hb : fa.layout, hl : labelOffsets fa.lines with
    | .ok bin, .ok labels =>
      if h : bin.relocs = [] ∧ bin.traps = [] then
        some ⟨label, copy, bin, labels, hb, hl, hs, h.1, h.2⟩
      else none
    | _, _ => none
  else none

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa

/-- Admission for the recorded artifact, independent of the lowering or allocation route. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  pure ⟨source, machine⟩

private theorem exec_selfOrr (env : Env) (s : Arm.ArmState) :
    ∃ i, selfOrr.toArmInst env = .ok i ∧
      Arm.exec_inst i s = Arm.w .PC (Arm.r .PC s + 4) s := by
  let i : Arm.Logical_shifted_reg_cls :=
    { sf := 1, opc := 1, shift := 0, N := 0, Rm := 0, imm6 := 0, Rn := 0, Rd := 0 }
  refine ⟨.DPR (.Logical_shifted_reg i), rfl, ?_⟩
  change Arm.DPR.exec_logical_shifted_reg _ s = _
  simp (config := {decide := true}) [i, Arm.DPR.exec_logical_shifted_reg,
    Arm.DPR.decode_op, Arm.DPR.exec_logical_shifted_reg_op, Arm.decode_shift,
    Arm.shift_reg, Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr]
  unfold Arm.write_pc Arm.read_pc
  rw [Arm.w_of_w_commute (by decide : Arm.StateField.GPR 0#5 ≠ .PC)]
  exact congrArg (Arm.w .PC (Arm.r .PC s + 4)) Arm.w_irrelevant

private theorem Machine.retStep {fa : FnAsm} (a : Machine fa)
    {X : ExtSem} {H : ArmHooks} {base : BitVec 64} {s : Arm.ArmState} {j : Nat}
    (fit : 4 * a.bin.words.size ≤ 2 ^ 64)
    (line : fa.lines.toList[j]? = some (.ins .ret))
    (prog : s.program = a.bin.program base)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (err : Arm.r .ERR s = .None) :
    ArmStepX X H fa s = Arm.w .PC (xreg 30 s) s := by
  obtain ⟨i, hi, hs⟩ := armStepX_ins (X := X) (H := H) a.layout a.offsets fit line rfl prog pc err
  obtain ⟨i', he, he'⟩ := exec_ret ⟨lineOffset fa.lines.toList j, (a.labels[·]?)⟩ s
  rw [hi] at he
  cases he
  exact hs.trans he'

private theorem Machine.run {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry a.bin base ra s) :
    runX (ArmStepX X H fa) (if a.copy then 2 else 1) s = Arm.w .PC ra s := by
  have fit : 4 * a.bin.words.size ≤ 2 ^ 64 := by have := entry.fits; omega
  let j := a.label.toList.length
  have hoff : lineOffset fa.lines.toList j = 0 := by
    rw [a.lines]
    dsimp only [j]
    cases a.label <;> rfl
  have pc₀ : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j) := by
    simp [hoff, entry.pc]
  cases hc : a.copy
  · have hret : fa.lines.toList[j]? = some (.ins .ret) := by
      rw [a.lines, hc]
      dsimp only [j]
      cases a.label <;> rfl
    change ArmStepX X H fa s = _
    rw [a.retStep fit hret entry.program pc₀ entry.err, entry.lr]
  · have hcopy : fa.lines.toList[j]? = some (.ins selfOrr) := by
      rw [a.lines, hc]
      dsimp only [j]
      cases a.label <;> rfl
    have hret : fa.lines.toList[j + 1]? = some (.ins .ret) := by
      rw [a.lines, hc]
      dsimp only [j]
      cases a.label <;> rfl
    have off₁ : lineOffset fa.lines.toList (j + 1) = 4 := by
      rw [lineOffset_succ _ _ _ hcopy, hoff]; rfl
    obtain ⟨i, hi, he⟩ := armStepX_ins (X := X) (H := H) a.layout a.offsets fit
      hcopy rfl entry.program pc₀ entry.err
    obtain ⟨i', hi', he'⟩ := exec_selfOrr ⟨lineOffset fa.lines.toList j, (a.labels[·]?)⟩ s
    rw [hi] at hi'
    cases hi'
    have step₁ : ArmStepX X H fa s = Arm.w .PC (base + 4) s := by
      rw [he, he', entry.pc]
    let u := Arm.w .PC (base + 4) s
    have prog₁ : u.program = a.bin.program base := (Arm.w_program ..).trans entry.program
    have pc₁ : Arm.r .PC u = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (j + 1)) := by
      rw [off₁]; exact Arm.r_of_w_same
    have err₁ : Arm.r .ERR u = .None := (Arm.r_of_w_different (by decide)).trans entry.err
    have lr₁ : xreg 30 u = ra := (Arm.r_of_w_different (by decide)).trans entry.lr
    change ArmStepX X H fa (ArmStepX X H fa s) = _
    rw [step₁, a.retStep fit hret prog₁ pc₁ err₁, lr₁]
    exact Arm.w_of_w_shadow

private theorem result_x0 (w : Width) (s : Arm.ArmState) :
    VHolds (reduced w s) (regVal (Arm.w .PC ra s) (.x 0)) := by
  change ((xreg 0 (Arm.w .PC ra s)).setWidth 128).setWidth w.ty.width =
    (xreg 1 s ++ xreg 0 s).setWidth w.ty.width
  have h : xreg 0 (Arm.w .PC ra s) = xreg 0 s := Arm.r_of_w_different (by decide)
  rw [h, BitVec.setWidth_setWidth_of_le _ (Nat.le_trans w.le64 (by decide))]
  calc
    _ = ((xreg 1 s ++ xreg 0 s).setWidth 64).setWidth w.ty.width := by
      rw [BitVec.setWidth_append_eq_right]
    _ = _ := BitVec.setWidth_setWidth_of_le _ w.le64

/-- The checked artifact returns the exact CLIF reduction result and preserves the
world and the ABI's callee-saved registers. The only premises besides the certificate
are loading/entering the two machines and the initial memory agreement. -/
theorem backend_correct_ireduce_leaf {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f [argument s] cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let out := reduced a.source.width s
    let final := runX (ArmStepX X H fa) (if a.machine.copy then 2 else 1) s
    Clif.runLoop env p (fuel + 2) cs = .returned [out] cs.mem.leave ∧
      ArmRet ra s final ∧ VHolds out (regVal final (.x 0)) ∧
      final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  rw [a.machine.run entry]
  refine ⟨source_return a.source entered env p fuel, ?_, result_x0 _ s,
    Arm.ArmState.mem_w_eq_mem .., Arm.w_program .., ?_⟩
  · exact ⟨Arm.r_of_w_same, (Arm.r_of_w_different (by decide)).trans entry.err,
      Arm.r_of_w_different (by decide), fun _ _ => Arm.r_of_w_different (by simp),
      fun n _ _ => congrArg (BitVec.setWidth 64) (Arm.r_of_w_different (by simp))⟩
  · intro addr b hv hb
    simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
    simpa only [Arm.read_mem, Arm.ArmState.mem_w_eq_mem] using memory addr b hv hb

end E2E.IreduceLeaf
