import FV.E2E.I128ArithLeaf

namespace E2E.I128Arith

open Backend

private def source (op : String) : Option Clif.Function := do
  let [p] := (Clif.parseFile ("function %arith_demo(i128, i128) -> i128 fast {\n" ++
    s!"block0(v11: i128, v19: i128):\n  v51 = {op} v11, v19\n  return v51\n" ++ "}\n")).funcs | none
  p.func.toOption

private def emit (ops : List MInst) : Except String FnAsm :=
  let a : AFunc :=
    { name := "arith_demo", frameSize := 0, slotBase := 0, frame := false,
      blocks := #[(0, ([AInst.prologue] ++ ops.map AInst.inst ++ [AInst.epilogueRet]).toArray)] }
  emitFunc 4 a

private def checkedWords (f : Clif.Function) (ops : List MInst) : Option (Array (BitVec 32)) := do
  let fa ← (emit ops).toOption
  let c ← check f fa
  pure c.machine.bin.words

private def words (op : String) (ops : List MInst) : Option (Array (BitVec 32)) := do
  checkedWords (← source op) ops

private def adds := MInst.aluRRR .addS .size64 (.x 0) (.x 0) (.x 2)
private def adc := MInst.aluRRR .adc .size64 (.x 1) (.x 1) (.x 3)
private def subs := MInst.aluRRR .subS .size64 (.x 0) (.x 0) (.x 2)
private def sbc := MInst.aluRRR .sbc .size64 (.x 1) (.x 1) (.x 3)

#guard words "iadd" [adds, adc] == some #[0xab020000, 0x9a030021, 0xd65f03c0]
#guard words "isub" [subs, sbc] == some #[0xeb020000, 0xda030021, 0xd65f03c0]
#guard (words "iadd" [adc, adds]).isNone
#guard (words "isub" [subs, adc]).isNone
#guard (words "iadd" [adds, MInst.aluRRR .subS .size64 (.x 4) (.x 1) (.x 3), adc]).isNone
#guard (words "iadd" [adds, .movWide .movZ (.x 4) ⟨0, 0⟩ .size64, adc]).isSome

private def madd (d n m : Nat) (a : Reg) : MInst :=
  .aluRRRR .mAdd .size64 (.x d) (.x n) (.x m) a

private def mulHigh (signed : Bool) (d n m : Nat) : MInst :=
  .aluRRR (if signed then .sMulH else .uMulH) .size64 (.x d) (.x n) (.x m)

private def fullMul (signed : Bool) : List MInst :=
  [mulHigh signed 5 0 2, madd 7 0 3 (.x 5), madd 1 1 2 (.x 7), madd 0 0 2 .xzr]

#guard (words "imul" (fullMul false)).isSome
#guard (words "imul" (fullMul true)).isNone
#guard (words "imul" [mulHigh false 5 0 2, madd 1 0 3 (.x 5), madd 0 0 2 .xzr]).isNone

private def extended (signed : Bool) : Option Clif.Function := do
  let ext := if signed then "sextend" else "uextend"
  let [p] := (Clif.parseFile ("function %ext_demo(i64, i64) -> i128 fast {\n" ++
    s!"block0(v11: i64, v19: i64):\n  v20 = {ext}.i128 v11\n  v21 = {ext}.i128 v19\n" ++
    "  v51 = imul v20, v21\n  return v51\n}\n")).funcs | none
  p.func.toOption

private def extWords (src machine : Bool) : Option (Array (BitVec 32)) := do
  checkedWords (← extended src) [madd 3 0 1 .xzr, mulHigh machine 1 0 1, .mov .size64 (.x 0) (.x 3)]

#guard extWords false false == some #[0x9b017c03, 0x9bc17c01, 0xaa0303e0, 0xd65f03c0]
#guard extWords true true == some #[0x9b017c03, 0x9b417c01, 0xaa0303e0, 0xd65f03c0]
#guard (extWords true false).isNone
#guard (extWords false true).isNone

end E2E.I128Arith
