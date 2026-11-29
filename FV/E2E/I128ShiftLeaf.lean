import FV.E2E.I128ShiftMachine
import FV.E2E.I128ShiftRun

namespace E2E.I128Shift

open Backend Backend.Proof

private def wideOut (op : Op) (a : Expr) : Outputs :=
  let hi := Expr.input 1
  let lo := Expr.input 0
  let inv := Expr.compl a
  match op with
  | .left =>
    let l := Expr.shift .left true lo a
    let h := Expr.bor (.shift .left true hi a) (.shift .right true (.fixed .shr1 lo) inv)
    ⟨.select a l h, .select a .zero l⟩
  | .right | .signed =>
    let l := Expr.bor (.shift .right true lo a) (.shift .left true (.fixed .shl1 hi) inv)
    let h := Expr.shift op true hi a
    ⟨.select a (if op = .signed then .fixed .sign hi else .zero) h, .select a h l⟩

private theorem wideOut_eval (op : Op) (s : Arm.ArmState) (a : Expr) :
    ((wideOut op a).hi.eval s ++ (wideOut op a).lo.eval s) =
      op.eval (xreg 1 s ++ xreg 0 s) (a.eval s) := by
  rw [← widePair_eq]
  cases op <;> simp [wideOut, Expr.eval, shiftWord, Sz, complWord, Fixed.eval, widePair]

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
      Width.bits, Width.ty, Clif.Ty.width, Sz, Ext.eval, Ext.signed, Ext.bits, Op.eval,
      mask_amount, Mask.bits, BitVec.setWidth_setWidth_of_le] using e3
  | b16 =>
    cases op <;> simpa [a4, narrowOut, prepAmount, prepData, Expr.eval, shiftWord,
      Width.bits, Width.ty, Clif.Ty.width, Sz, Ext.eval, Ext.signed, Ext.bits, Op.eval,
      mask_amount, Mask.bits, BitVec.setWidth_setWidth_of_le] using e4

private theorem mod_pair (hi lo : BitVec 64) (w : Nat) (hw : w ∣ 2 ^ 64) :
    (hi ++ lo).toNat % w = lo.toNat % w := by
  have h : (hi ++ lo).setWidth 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi', decide_true, Bool.true_and, ite_true]
  rw [← Nat.mod_mod_of_dvd _ hw, ← BitVec.toNat_setWidth, h]

def Form.accept (form : Form) (op : Op) (r : Outputs) : Prop :=
  match form with
  | .wide _ => r = wideOut op (.input 2)
  | .wideDup .. => r = wideOut op (.extend .u8 (.input 2))
  | .narrow w => r.lo = narrowOut w op (.input 2)
  | .narrowConcat w .. => r.lo = narrowOut w op (.input 1)

instance Form.acceptDec (f : Form) (op : Op) (r : Outputs) : Decidable (f.accept op r) := by
  cases f <;> unfold Form.accept <;> infer_instance

def Form.returned (s : Arm.ArmState) (form : Form) : Clif.Val :=
  match form with
  | .wide _ | .wideDup .. => pairVal (xreg 1 s) (xreg 0 s)
  | .narrow w | .narrowConcat w .. => gprVal w.ty 0 s

private theorem result_sound (form : Form) (op : Op) (r : Outputs) {s t : Arm.ArmState}
    (h : form.accept op r) (hi : xreg 1 t = r.hi.eval s) (lo : xreg 0 t = r.lo.eval s) :
    form.returned t = form.result op s := by
  cases form with
  | wide w =>
    change r = wideOut op (.input 2) at h
    subst r
    have he := wideOut_eval op s (.input 2)
    rw [← hi, ← lo] at he
    apply congrArg (fun b : BitVec 128 => (⟨.i128, b⟩ : Clif.Val))
    change xreg 1 t ++ xreg 0 t = op.eval (xreg 1 s ++ xreg 0 s) ((xreg 2 s).setWidth w.bits)
    rw [he]
    simp only [Expr.eval, Op.eval, BitVec.toNat_setWidth]
    congr 1
    cases w <;> exact (Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2 ^ _)).symm
  | wideDup ex amt =>
    change r = wideOut op (.extend .u8 (.input 2)) at h
    subst r
    have he := wideOut_eval op s (.extend .u8 (.input 2))
    rw [← hi, ← lo] at he
    let a := ((xreg 2 s).setWidth 8).setWidth 64
    apply congrArg (fun b : BitVec 128 => (⟨.i128, b⟩ : Clif.Val))
    change xreg 1 t ++ xreg 0 t = op.eval (xreg 1 s ++ xreg 0 s) (a ++ a)
    rw [he]
    change op.shift (xreg 1 s ++ xreg 0 s) (a.toNat % 128) =
      op.shift (xreg 1 s ++ xreg 0 s) ((a ++ a).toNat % 128)
    rw [mod_pair _ _ _ (by decide)]
  | narrow w =>
    change r.lo = narrowOut w op (.input 2) at h
    apply congrArg (fun b : BitVec w.bits => (⟨w.ty, b⟩ : Clif.Val))
    change (xreg 0 t).setWidth w.bits = op.eval ((xreg 0 s).setWidth w.bits) (xreg 3 s ++ xreg 2 s)
    rw [lo, h, narrowOut_eval]
    exact congrArg (op.shift ((xreg 0 s).setWidth w.bits))
      (mod_pair _ _ _ (by cases w <;> decide)).symm
  | narrowConcat w _ _ =>
    change r.lo = narrowOut w op (.input 1) at h
    apply congrArg (fun b : BitVec w.bits => (⟨w.ty, b⟩ : Clif.Val))
    change (xreg 0 t).setWidth w.bits = op.eval ((xreg 0 s).setWidth w.bits) (xreg 2 s ++ xreg 1 s)
    rw [lo, h, narrowOut_eval]
    exact congrArg (op.shift ((xreg 0 s).setWidth w.bits))
      (mod_pair _ _ _ (by cases w <;> decide)).symm

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  spec : source.form.accept source.op machine.out

/-- Validate the original typed shift and the dataflow of the actual laid-out artifact. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : source.form.accept source.op machine.out then some ⟨source, machine, h⟩ else none

/-- The emitted shift artifact returns the original CLIF shift for every argument, with the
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
