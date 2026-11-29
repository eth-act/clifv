import FV.E2E.I128ShiftBits
import FV.E2E.Statement
import FV.Backend.Lowering.StockI128

namespace E2E.I128Shift

open Backend

inductive Width where
  | b8 | b16 | b32 | b64
  deriving DecidableEq, Repr

def Width.ty : Width → Clif.Ty
  | .b8 => .i8 | .b16 => .i16 | .b32 => .i32 | .b64 => .i64

def Width.bits (w : Width) : Nat := w.ty.width

def Width.ofTy : Clif.Ty → Option Width
  | .i8 => some .b8 | .i16 => some .b16 | .i32 => some .b32 | .i64 => some .b64 | _ => none

inductive SourceOp where
  | shift (op : Op)
  | rotate (left : Bool)
  deriving DecidableEq

def SourceOp.clif : SourceOp → Clif.BinaryOp
  | .shift op => op.clif
  | .rotate true => .rotl
  | .rotate false => .rotr

def SourceOp.ofClif : Clif.BinaryOp → Option SourceOp
  | .ishl => some (.shift .left)
  | .ushr => some (.shift .right)
  | .sshr => some (.shift .signed)
  | .rotl => some (.rotate true)
  | .rotr => some (.rotate false)
  | _ => none

def SourceOp.apply (op : SourceOp) {w : Nat} (x : BitVec w) (n : Nat) : BitVec w :=
  match op with
  | .shift op => op.shift x n
  | .rotate true => x.rotateLeft n
  | .rotate false => x.rotateRight n

def SourceOp.eval (op : SourceOp) {w v : Nat} (x : BitVec w) (a : BitVec v) : BitVec w :=
  op.apply x (a.toNat % w)

theorem SourceOp.eval_clif (op : SourceOp) {w v : Nat} (x : BitVec w) (a : BitVec v) :
    Clif.Sem.shift op.clif x a = some (op.eval x a) := by
  cases op with
  | shift op => exact op.eval_clif x a
  | rotate left => cases left <;> rfl

/-- In addition to shifts on explicit operands, the stock filetests construct an amount
from two halves, either a duplicated zero-extended byte or two independent i64 arguments. -/
inductive Form where
  | wide (w : Width)
  | wideDup (extended amount : Nat)
  | widePair
  | narrow (w : Width)
  | narrowConcat (w : Width) (hi amount : Nat)
  deriving DecidableEq

def Form.retTy : Form → Clif.Ty
  | .wide _ | .wideDup .. | .widePair => .i128
  | .narrow w | .narrowConcat w .. => w.ty

def Form.tys : Form → List Clif.Ty
  | .wide w => [.i128, w.ty]
  | .wideDup .. => [.i128, .i8]
  | .widePair => [.i128, .i128]
  | .narrow w => [w.ty, .i128]
  | .narrowConcat w .. => [w.ty, .i64, .i64]

def Form.params (a b : Nat) : Form → List (Nat × Clif.Ty)
  | .wide w => [(a, .i128), (b, w.ty)]
  | .wideDup .. => [(a, .i128), (b, .i8)]
  | .widePair => [(a, .i128), (b, .i128)]
  | .narrow w => [(a, w.ty), (b, .i128)]
  | .narrowConcat w hi _ => [(a, w.ty), (b, .i64), (hi, .i64)]

def Form.body (op : SourceOp) (a b d : Nat) (form : Form) : List Clif.Stmt :=
  let go := fun amt => ⟨[d], .binary op.clif form.retTy a amt⟩
  match form with
  | .wide _ | .widePair | .narrow _ => [go b]
  | .wideDup x amt => [⟨[x], .extend .uextend .i64 b⟩, ⟨[amt], .iconcat .i64 x x⟩, go amt]
  | .narrowConcat _ hi amt => [⟨[amt], .iconcat .i64 b hi⟩, go amt]

def Form.ids (a b d : Nat) : Form → List Nat
  | .wide _ | .widePair | .narrow _ => [a, b, d]
  | .wideDup x amt => [a, b, d, x, amt]
  | .narrowConcat _ hi amt => [a, b, d, hi, amt]

structure Source (f : Clif.Function) where
  op : SourceOp
  form : Form
  block : Clif.Block
  lhs : Nat
  rhs : Nat
  dst : Nat
  blocks : f.blocks = [block]
  params : block.params = form.params lhs rhs
  body : block.body = form.body op lhs rhs dst
  ret : block.term = .ret [dst]
  slots : f.slots = []
  signature : f.sig.params = form.tys.map (fun t => { ty := t }) ∧
    f.sig.returns = [{ ty := form.retTy }]
  distinct : (form.ids lhs rhs dst).Nodup

private def classify (b : Clif.Block) : Option (Form × Nat × Nat × Nat × SourceOp) := do
  let .ret [d] := b.term | none
  match b.params, b.body with
  | [(a, .i128), (n, .i128)], [⟨_, .binary op _ _ _⟩] =>
    return (.widePair, a, n, d, ← SourceOp.ofClif op)
  | [(a, .i128), (n, ty)], [⟨_, .binary op _ _ _⟩] =>
    return (.wide (← Width.ofTy ty), a, n, d, ← SourceOp.ofClif op)
  | [(a, .i128), (n, .i8)], [⟨[x], .extend .uextend ..⟩, ⟨[amt], .iconcat ..⟩, ⟨_, .binary op _ _ _⟩] =>
    return (.wideDup x amt, a, n, d, ← SourceOp.ofClif op)
  | [(a, ty), (n, .i128)], [⟨_, .binary op _ _ _⟩] =>
    return (.narrow (← Width.ofTy ty), a, n, d, ← SourceOp.ofClif op)
  | [(a, ty), (n, .i64), (hi, .i64)], [⟨[amt], .iconcat ..⟩, ⟨_, .binary op _ _ _⟩] =>
    return (.narrowConcat (← Width.ofTy ty) hi amt, a, n, d, ← SourceOp.ofClif op)
  | _, _ => none

/-- Recognize the CLIF dataflow without depending on SSA IDs, names, or native allocation. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let (form, a, n, d, op) ← classify b
  if h : f.blocks = [b] ∧ b.params = form.params a n ∧ b.body = form.body op a n d ∧
      b.term = .ret [d] ∧ f.slots = [] ∧ f.sig.params = form.tys.map (fun t => { ty := t }) ∧
      f.sig.returns = [{ ty := form.retTy }] ∧ (form.ids a n d).Nodup then
    let ⟨hb, hp, hi, ht, hs, ha, hr, hd⟩ := h
    some ⟨op, form, b, a, n, d, hb, hp, hi, ht, hs, ⟨ha, hr⟩, hd⟩
  else none

def Form.argLocs : Form → List (List (ArgLoc × Nat))
  | .wide w => [[(.reg (.x 0), 8), (.reg (.x 1), 8)], [(.reg (.x 2), w.bits / 8)]]
  | .wideDup .. => [[(.reg (.x 0), 8), (.reg (.x 1), 8)], [(.reg (.x 2), 1)]]
  | .widePair => [[(.reg (.x 0), 8), (.reg (.x 1), 8)], [(.reg (.x 2), 8), (.reg (.x 3), 8)]]
  | .narrow w => [[(.reg (.x 0), w.bits / 8)], [(.reg (.x 2), 8), (.reg (.x 3), 8)]]
  | .narrowConcat w .. => [[(.reg (.x 0), w.bits / 8)], [(.reg (.x 1), 8)], [(.reg (.x 2), 8)]]

def Form.retLocs : Form → List (List Reg)
  | .wide _ | .wideDup .. | .widePair => [[.x 0, .x 1]]
  | .narrow _ | .narrowConcat .. => [[.x 0]]

/-- Narrow arguments and returns use their low bits; native i128 arguments use aligned pairs. -/
theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok (a.form.argLocs, 0) ∧
    Stock.retLocs128 f.sig = .ok a.form.retLocs := by
  have p := a.signature.1
  have r := a.signature.2
  unfold Stock.sigArgLocs128 Stock.retLocs128 sigRets sigParamBytes sigArgLocs
  unfold sigArgs
  rw [p, r]
  cases a.form with
  | wide w | narrow w => cases w <;> constructor <;> rfl
  | narrowConcat w hi amt =>
    cases w <;> constructor <;>
      simp only [Form.tys, Form.argLocs, Form.retTy, Form.retLocs, Width.ty, Width.bits] <;>
      (first | rfl | cbv)
  | wideDup _ _ | widePair => constructor <;> rfl

def gprVal (ty : Clif.Ty) (n : Nat) (s : Arm.ArmState) : Clif.Val :=
  ⟨ty, (xreg n s).setWidth ty.width⟩

def pairVal (hi lo : BitVec 64) : Clif.Val := ⟨.i128, hi ++ lo⟩

def Form.arguments (s : Arm.ArmState) : Form → List Clif.Val
  | .wide w => [pairVal (xreg 1 s) (xreg 0 s), gprVal w.ty 2 s]
  | .wideDup .. => [pairVal (xreg 1 s) (xreg 0 s), gprVal .i8 2 s]
  | .widePair => [pairVal (xreg 1 s) (xreg 0 s), pairVal (xreg 3 s) (xreg 2 s)]
  | .narrow w => [gprVal w.ty 0 s, pairVal (xreg 3 s) (xreg 2 s)]
  | .narrowConcat w .. => [gprVal w.ty 0 s, gprVal .i64 1 s, gprVal .i64 2 s]

def Form.input (s : Arm.ArmState) (form : Form) : BitVec form.retTy.width :=
  match form with
  | .wide _ | .wideDup .. | .widePair => xreg 1 s ++ xreg 0 s
  | .narrow w | .narrowConcat w .. => (xreg 0 s).setWidth w.bits

def Form.amount (s : Arm.ArmState) : Form → Clif.Val
  | .wide w => gprVal w.ty 2 s
  | .wideDup .. =>
    let a := ((xreg 2 s).setWidth 8).setWidth 64
    pairVal a a
  | .widePair | .narrow _ => pairVal (xreg 3 s) (xreg 2 s)
  | .narrowConcat .. => pairVal (xreg 2 s) (xreg 1 s)

def Form.result (op : SourceOp) (s : Arm.ArmState) (a : Form) : Clif.Val :=
  ⟨a.retTy, op.eval (a.input s) (a.amount s).bits⟩

end E2E.I128Shift
