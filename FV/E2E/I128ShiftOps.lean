import FV.E2E.I128ShiftBits
import FV.Backend.Proof.RefinesInsts2
import FV.E2E.Statement

namespace E2E.I128Shift

open Backend Backend.Proof

/-- Restrict code to ordinary caller-saved general-purpose registers. -/
abbrev Gpr := Fin 18

def Gpr.bits (a : Gpr) : BitVec 5 := BitVec.ofNat 5 a.val

abbrev Src := Option Gpr

def Src.reg : Src → Reg
  | some n => .x n
  | none => .xzr

def Src.decode : Reg → Option Src
  | .x n => if h : n < 18 then some (some ⟨n, h⟩) else none
  | .xzr => some none
  | _ => none

def Sz (wide : Bool) : Nat := if wide then 64 else 32

def Op.alu : Op → ALUOp
  | .left => .lsl | .right => .lsr | .signed => .asr

def Op.ofAlu : ALUOp → Option Op
  | .lsl => some .left | .lsr => some .right | .asr => some .signed | _ => none

inductive Ext where
  | u8 | u16 | s8 | s16
  deriving DecidableEq

def Ext.signed : Ext → Bool
  | .s8 | .s16 => true | _ => false

def Ext.bits : Ext → Nat
  | .u8 | .s8 => 8 | .u16 | .s16 => 16

def Ext.bfm (e : Ext) : BfmOp := if e.signed then .sBfm else .uBfm

def Ext.eval (e : Ext) (x : BitVec 64) : BitVec 64 :=
  let a := x.setWidth e.bits
  if e.signed then (a.signExtend 32).setWidth 64 else a.setWidth 64

inductive Fixed where
  | shl1 | shr1 | sign
  deriving DecidableEq

def Fixed.kind : Fixed → ShiftOp
  | .shl1 => .lsl | .shr1 => .lsr | .sign => .asr

def Fixed.count : Fixed → Nat
  | .sign => 63 | _ => 1

def Fixed.eval : Fixed → BitVec 64 → BitVec 64
  | .shl1 => fun x => x <<< (1 : Nat)
  | .shr1 => fun x => x >>> (1 : Nat)
  | .sign => fun x => x.sshiftRight 63

inductive Mask where
  | low3 | low4
  deriving DecidableEq

def Mask.bits : Mask → Nat
  | .low3 => 3 | .low4 => 4

def Mask.value (m : Mask) : Nat := 2 ^ m.bits - 1

def Mask.eval (m : Mask) (x : BitVec 64) : BitVec 64 := (x.setWidth m.bits).setWidth 64

inductive Expr where
  | input (n : Gpr)
  | zero
  | shift (op : Op) (wide : Bool) (val amt : Expr)
  | fixed (op : Fixed) (val : Expr)
  | mask (m : Mask) (val : Expr)
  | extend (op : Ext) (val : Expr)
  | compl (val : Expr)
  | bor (a b : Expr)
  | select (amt yes no : Expr)
  deriving DecidableEq

def shiftWord (op : Op) (wide : Bool) (x a : BitVec 64) : BitVec 64 :=
  (op.eval (x.setWidth (Sz wide)) a).setWidth 64

def complWord (x : BitVec 64) : BitVec 64 := ((~~~(x.setWidth 32)).setWidth 64)

def Expr.eval (s : Arm.ArmState) : Expr → BitVec 64
  | .input n => xreg n s
  | .zero => 0
  | .shift op w x a => shiftWord op w (x.eval s) (a.eval s)
  | .fixed op x => op.eval (x.eval s)
  | .mask m x => m.eval (x.eval s)
  | .extend op x => op.eval (x.eval s)
  | .compl x => complWord (x.eval s)
  | .bor a b => a.eval s ||| b.eval s
  | .select a y n => if (a.eval s).getLsbD 6 then y.eval s else n.eval s

inductive Effect (α : Type) where
  | write (d : Gpr) (value : α)
  | test6 (amt : α)

inductive Ins where
  | shift (op : Op) (wide : Bool) (d n m : Gpr)
  | fixed (op : Fixed) (d n : Gpr)
  | mask (op : Mask) (d n : Gpr)
  | extend (op : Ext) (d n : Gpr)
  | compl (d n : Gpr)
  | bor (d n m : Gpr)
  | test6 (n : Gpr)
  | select (d : Gpr) (n m : Src)

def Ins.asm : Ins → Insn
  | .shift op w d n m => .aluRRR op.alu w (.x d) (.x n) (.x m)
  | .fixed op d n => .shiftImm op.kind true (.x d) (.x n) op.count
  | .mask op d n => .logicImm .and false (.x d) (.x n) op.value
  | .extend op d n => .bfm op.bfm false (.x d) (.x n) 0 (op.bits - 1)
  | .compl d n => .aluRRR .orrNot false (.x d) .xzr (.x n)
  | .bor d n m => .aluRRR .orr true (.x d) (.x n) (.x m)
  | .test6 n => .logicImm .andS true .xzr (.x n) 64
  | .select d n m => .csel (.x d) n.reg m.reg .ne

private def gpr (n : Nat) : Option Gpr := if h : n < 18 then some ⟨n, h⟩ else none

private def recognize (i : Insn) : Option Ins := do
  match i with
  | .aluRRR .orr true (.x d) (.x n) (.x m) => return .bor (← gpr d) (← gpr n) (← gpr m)
  | .aluRRR .orrNot false (.x d) .xzr (.x n) => return .compl (← gpr d) (← gpr n)
  | .aluRRR op w (.x d) (.x n) (.x m) => return .shift (← Op.ofAlu op) w (← gpr d) (← gpr n) (← gpr m)
  | .shiftImm .lsl true (.x d) (.x n) 1 => return .fixed .shl1 (← gpr d) (← gpr n)
  | .shiftImm .lsr true (.x d) (.x n) 1 => return .fixed .shr1 (← gpr d) (← gpr n)
  | .shiftImm .asr true (.x d) (.x n) 63 => return .fixed .sign (← gpr d) (← gpr n)
  | .bfm .uBfm false (.x d) (.x n) 0 7 => return .extend .u8 (← gpr d) (← gpr n)
  | .bfm .uBfm false (.x d) (.x n) 0 15 => return .extend .u16 (← gpr d) (← gpr n)
  | .bfm .sBfm false (.x d) (.x n) 0 7 => return .extend .s8 (← gpr d) (← gpr n)
  | .bfm .sBfm false (.x d) (.x n) 0 15 => return .extend .s16 (← gpr d) (← gpr n)
  | .logicImm .and false (.x d) (.x n) 7 => return .mask .low3 (← gpr d) (← gpr n)
  | .logicImm .and false (.x d) (.x n) 15 => return .mask .low4 (← gpr d) (← gpr n)
  | .logicImm .andS true .xzr (.x n) 64 => return .test6 (← gpr n)
  | .csel (.x d) n m .ne => return .select (← gpr d) (← Src.decode n) (← Src.decode m)
  | _ => none

def Ins.decode (i : Insn) : Option { d : Ins // i = d.asm } := do
  let d ← recognize i
  if h : i = d.asm then some ⟨d, h⟩ else none

def Src.eval (s : Arm.ArmState) : Src → BitVec 64
  | some r => xreg r s | none => 0

def neqFlag (s : Arm.ArmState) : Bool := Arm.r (.FLAG .Z) s == 0#1

def Ins.effect (s : Arm.ArmState) : Ins → Effect (BitVec 64)
  | .shift op w d n m => .write d (shiftWord op w (xreg n s) (xreg m s))
  | .fixed op d n => .write d (op.eval (xreg n s))
  | .mask m d n => .write d (m.eval (xreg n s))
  | .extend op d n => .write d (op.eval (xreg n s))
  | .compl d n => .write d (complWord (xreg n s))
  | .bor d n m => .write d (xreg n s ||| xreg m s)
  | .test6 n => .test6 (xreg n s)
  | .select d n m => .write d (if neqFlag s then n.eval s else m.eval s)

def Effect.step (s : Arm.ArmState) : Effect (BitVec 64) → Arm.ArmState
  | .write d v => Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR d.bits) v s)
  | .test6 a => Arm.write_pstate (Arm.DPI.update_logical_imm_pstate (a &&& 64#64))
    (Arm.w .PC (Arm.r .PC s + 4) s)

end E2E.I128Shift
