import FV.E2E.I128ShiftRotate
import FV.E2E.I128ShiftRun

namespace E2E.I128Shift

open Backend Backend.Proof

private def prepData (w : Width) (op : Op) (a : Expr) : Expr :=
  match op, w with
  | .right, .b8 => .extend .u8 a
  | .right, .b16 => .extend .u16 a
  | .signed, .b8 => .extend .s8 a
  | .signed, .b16 => .extend .s16 a
  | _, _ => a

private def prepAmount (w : Width) (a : Expr) : Expr :=
  match w with
  | .b8 => .mask .low3 a | .b16 => .mask .low4 a | _ => a

private def narrowOut (w : Width) (op : Op) (a : Expr) : Expr :=
  .shift op (w = .b64) (prepData w op (.input 0)) (prepAmount w a)

private theorem mask_amount (m : Mask) (a : BitVec 64) :
    (m.eval a).toNat % 32 = (a.setWidth m.bits).toNat := by
  have h := (a.setWidth m.bits).isLt
  cases m <;> simp only [Mask.eval, Mask.bits, BitVec.toNat_setWidth] at * <;> omega

private theorem narrow_small (op : Op) (x : BitVec 64) (w n : Nat)
    (hw : w ≤ 16) (hn : n < w) :
    let v := match op with
      | .left => x.setWidth 32
      | .right => (x.setWidth w).setWidth 32
      | .signed => (x.setWidth w).signExtend 32
    (op.shift v n).setWidth w = op.shift (x.setWidth w) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have iw : i < 32 := by omega
  have sn : n + i < 32 := by omega
  cases op with
  | left =>
    simp [Op.shift, hi, iw]
  | right =>
    simp [Op.shift, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, sn]
  | signed =>
    simp only [Op.shift, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, hi, sn,
      Nat.not_le_of_gt iw, Nat.not_le_of_gt hi, BitVec.getLsbD_signExtend, decide_false,
      decide_true, Bool.not_false, Bool.true_and, ite_true]

private theorem narrowOut_eval (w : Width) (op : Op) (s : Arm.ArmState) (a : Expr) :
    ((narrowOut w op a).eval s).setWidth w.bits =
      op.eval ((xreg 0 s).setWidth w.bits) (a.eval s) := by
  let a3 := (a.eval s).setWidth 3
  let a4 := (a.eval s).setWidth 4
  have e3 := narrow_small op (xreg 0 s) 8 a3.toNat (by decide) a3.isLt
  have e4 := narrow_small op (xreg 0 s) 16 a4.toNat (by decide) a4.isLt
  cases w with
  | b64 | b32 => simp [narrowOut, prepAmount, prepData, Expr.eval, shiftWord, Width.bits, Width.ty,
      Clif.Ty.width, Sz, Op.eval, BitVec.setWidth_setWidth_of_le] <;> cases op <;> rfl
  | b8 =>
    cases op <;> simpa [a3, narrowOut, prepAmount, prepData, Expr.eval, shiftWord,
      Width.bits, Width.ty, Clif.Ty.width, Sz, Ext.eval, Ext.signed, Ext.bits, Ext.wide, Op.eval,
      mask_amount, Mask.bits, BitVec.setWidth_setWidth_of_le] using e3
  | b16 =>
    cases op <;> simpa [a4, narrowOut, prepAmount, prepData, Expr.eval, shiftWord,
      Width.bits, Width.ty, Clif.Ty.width, Sz, Ext.eval, Ext.signed, Ext.bits, Ext.wide, Op.eval,
      mask_amount, Mask.bits, BitVec.setWidth_setWidth_of_le] using e4

private theorem mod_pair (hi lo : BitVec 64) (w : Nat) (hw : w ∣ 2 ^ 64) :
    (hi ++ lo).toNat % w = lo.toNat % w := by
  have h : (hi ++ lo).setWidth 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi', decide_true, Bool.true_and, ite_true]
  rw [← Nat.mod_mod_of_dvd _ hw, ← BitVec.toNat_setWidth, h]

private def Form.wordAmount : Form → Expr
  | .wideDup .. => .extend .u8 (.input 2)
  | .narrowConcat .. => .input 1
  | .wideSwapped _ => .input 0
  | _ => .input 2

private theorem Form.wordAmount_mod (form : Form) (s : Arm.ArmState) :
    (form.wordAmount.eval s).toNat % form.inputTy.width =
      (form.amount s).bits.toNat % form.inputTy.width := by
  cases form with
  | wide w =>
    change (xreg 2 s).toNat % 128 = ((xreg 2 s).setWidth w.bits).toNat % 128
    rw [BitVec.toNat_setWidth]
    cases w <;> exact (Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2 ^ _)).symm
  | wideSwapped w =>
    change (xreg 0 s).toNat % 128 = ((xreg 0 s).setWidth w.bits).toNat % 128
    rw [BitVec.toNat_setWidth]
    cases w <;> exact (Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2 ^ _)).symm
  | wideDup _ _ =>
    let a := ((xreg 2 s).setWidth 8).setWidth 64
    change a.toNat % 128 = (a ++ a).toNat % 128
    exact (mod_pair _ _ _ (by decide)).symm
  | widePair =>
    exact (mod_pair (xreg 3 s) (xreg 2 s) 128 (by decide)).symm
  | narrow w =>
    exact (mod_pair (xreg 3 s) (xreg 2 s) w.bits (by cases w <;> decide)).symm
  | narrowConcat w _ _ =>
    exact (mod_pair (xreg 2 s) (xreg 1 s) w.bits (by cases w <;> decide)).symm
  | narrowSext32 _ =>
    exact (mod_pair (xreg 3 s) (xreg 2 s) 32 (by decide)).symm

private def wideExpected : SourceOp → Expr → Expr → Expr → Outputs
  | .shift op => wideOut op
  | .rotate left => wideRotateOut left

private def narrowExpected (w : Width) : SourceOp → Expr → Expr
  | .shift op => narrowOut w op
  | .rotate left => narrowRotateOut w left

private theorem wideExpected_eval (op : SourceOp) (s : Arm.ArmState) (lo hi a : Expr) :
    (wideExpected op lo hi a).hi.eval s ++ (wideExpected op lo hi a).lo.eval s =
      op.eval (hi.eval s ++ lo.eval s) (a.eval s) := by
  cases op with
  | shift op => exact wideOut_eval op s lo hi a
  | rotate left => exact wideRotateOut_eval left s lo hi a

private theorem narrowExpected_eval (w : Width) (op : SourceOp) (s : Arm.ArmState) (a : Expr) :
    ((narrowExpected w op a).eval s).setWidth w.bits =
      op.eval ((xreg 0 s).setWidth w.bits) (a.eval s) := by
  cases op with
  | shift op => exact narrowOut_eval w op s a
  | rotate left => exact narrowRotateOut_eval w left s a

def Form.accept (form : Form) (op : SourceOp) (r : Outputs) : Prop :=
  let a := form.wordAmount
  match form with
  | .wide _ | .wideDup .. | .widePair => r = wideExpected op (.input 0) (.input 1) a
  | .wideSwapped _ => r = wideExpected op (.input 2) (.input 3) a
  | .narrow w | .narrowConcat w .. => r.lo = narrowExpected w op a
  | .narrowSext32 _ => r.lo = .extend .s32 (narrowExpected .b32 op a)

instance Form.acceptDec (f : Form) (op : SourceOp) (r : Outputs) : Decidable (f.accept op r) := by
  cases f <;> unfold Form.accept <;> infer_instance

def Form.returned (s : Arm.ArmState) (form : Form) : Clif.Val :=
  match form with
  | .wide _ | .wideSwapped _ | .wideDup .. | .widePair => pairVal (xreg 1 s) (xreg 0 s)
  | .narrow w | .narrowConcat w .. => gprVal w.ty 0 s
  | .narrowSext32 _ => gprVal .i64 0 s

private theorem result_sound (form : Form) (op : SourceOp) (r : Outputs) {s t : Arm.ArmState}
    (h : form.accept op r) (hi : xreg 1 t = r.hi.eval s) (lo : xreg 0 t = r.lo.eval s) :
    form.returned t = form.result op s := by
  have amt := form.wordAmount_mod s
  have pair : xreg 1 t ++ xreg 0 t = r.hi.eval s ++ r.lo.eval s := by rw [hi, lo]
  cases form with
  | wide _ | wideDup _ _ | widePair =>
    simp only [Form.accept] at h
    rw [h] at pair
    apply congrArg (fun b : BitVec 128 => (⟨.i128, b⟩ : Clif.Val))
    exact pair.trans ((wideExpected_eval op s _ _ _).trans (congrArg (op.apply (xreg 1 s ++ xreg 0 s)) amt))
  | wideSwapped w =>
    simp only [Form.accept] at h
    rw [h] at pair
    apply congrArg (fun b : BitVec 128 => (⟨.i128, b⟩ : Clif.Val))
    exact pair.trans ((wideExpected_eval op s _ _ _).trans (congrArg (op.apply (xreg 3 s ++ xreg 2 s)) amt))
  | narrow w | narrowConcat w _ _ =>
    simp only [Form.accept] at h
    rw [h] at lo
    have he := (congrArg (BitVec.setWidth w.bits) lo).trans (narrowExpected_eval w op s _)
    apply congrArg (fun b : BitVec w.bits => (⟨w.ty, b⟩ : Clif.Val))
    exact he.trans (congrArg (op.apply ((xreg 0 s).setWidth w.bits)) amt)
  | narrowSext32 id =>
    simp only [Form.accept] at h
    rw [h] at lo
    have he := (narrowExpected_eval .b32 op s (.input 2)).trans
      (congrArg (op.apply ((xreg 0 s).setWidth 32)) amt)
    apply congrArg (fun b : BitVec 64 => (⟨.i64, b⟩ : Clif.Val))
    change (xreg 0 t).setWidth 64 = _
    rw [BitVec.setWidth_eq, lo]
    change Clif.Sem.sextend 64 (((narrowExpected .b32 op (.input 2)).eval s).setWidth 32) = _
    exact congrArg (Clif.Sem.sextend 64) he

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  spec : source.form.accept source.op machine.out

/-- Validate the original typed shift or rotate and the dataflow of the laid-out artifact. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : source.form.accept source.op machine.out then some ⟨source, machine, h⟩ else none

/-- The emitted artifact returns the original CLIF shift or rotate for every argument, with the
ABI's low-bit treatment of narrow arguments/returns, and preserves observable memory. -/
theorem backend_correct_i128_shift_leaf {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f (a.source.form.arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) a.machine.code.length s
    Clif.runLoop env p (fuel + a.source.block.body.length + 1) cs =
      .returned [a.source.form.returned final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  have src := a.source.run entered env p fuel
  obtain ⟨ret, hi, lo, mem, program⟩ := a.machine.run (X := X) (H := H) entry
  rw [result_sound a.source.form a.source.op a.machine.out a.spec hi lo]
  refine ⟨src, ret, mem, program, ?_⟩
  intro addr b hv hbytes
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hbytes
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr b hv hbytes

end E2E.I128Shift
