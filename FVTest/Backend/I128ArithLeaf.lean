import FV.E2E.I128ArithLeaf
import FV.E2E.I128OverflowLeaf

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

private def extendOne (op : String) (ins : MInst) : Option (Array (BitVec 32)) := do
  let [p] := (Clif.parseFile ("function %ext_one(i64) -> i128 fast {\n" ++
    s!"block0(v11: i64):\n  v51 = {op}.i128 v11\n  return v51\n" ++ "}\n")).funcs | none
  checkedWords (← p.func.toOption) [ins]

#guard extendOne "uextend" (.movWide .movZ (.x 1) ⟨0, 0⟩ .size64) == some #[0xd2800001, 0xd65f03c0]
#guard extendOne "sextend" (.aluRRImmShift .asr .size64 (.x 1) (.x 0) 63) == some #[0x937ffc01, 0xd65f03c0]
#guard (extendOne "sextend" (.movWide .movZ (.x 1) ⟨0, 0⟩ .size64)).isNone

private def unaryWords (body : String) (ops : List MInst) : Option (Array (BitVec 32)) := do
  let [p] := (Clif.parseFile ("function %unary_demo(i128) -> i128 {\n" ++
    "block0(v1: i128):\n" ++ body ++ "\n  return v9\n}\n")).funcs | none
  checkedWords (← p.func.toOption) ops

#guard unaryWords "  v9 = ineg v1"
  [.movWide .movZ (.x 3) ⟨0, 0⟩ .size64, .movWide .movZ (.x 5) ⟨0, 0⟩ .size64,
    .aluRRR .subS .size64 (.x 0) (.x 3) (.x 0), .aluRRR .sbc .size64 (.x 1) (.x 5) (.x 1)] ==
  some #[0xd2800003, 0xd2800005, 0xeb000060, 0xda0100a1, 0xd65f03c0]

private def complementAdd (rm : Reg) : List MInst :=
  [.aluRRR .orrNot .size64 (.x 5) .xzr (.x 0), .aluRRR .orrNot .size64 (.x 7) .xzr rm,
    .aluRRR .addS .size64 (.x 0) (.x 5) (.x 0), .aluRRR .adc .size64 (.x 1) (.x 7) (.x 1)]

#guard unaryWords "  v7 = bnot v1\n  v9 = iadd v7, v1" (complementAdd (.x 1)) ==
  some #[0xaa2003e5, 0xaa2103e7, 0xab0000a0, 0x9a0100e1, 0xd65f03c0]
#guard (unaryWords "  v7 = bnot v1\n  v9 = iadd v7, v1" (complementAdd (.x 0))).isNone

private def absCode (signReg : Reg) : List MInst :=
  [.aluRRImmShift .asr .size64 (.x 3) signReg 63, .aluRRR .eor .size64 (.x 5) (.x 1) (.x 3),
   .aluRRR .eor .size64 (.x 7) (.x 0) (.x 3), .aluRRR .subS .size64 (.x 0) (.x 7) (.x 3),
   .aluRRR .sbc .size64 (.x 1) (.x 5) (.x 3)]

#guard unaryWords "  v9 = iabs v1" (absCode (.x 1)) ==
  some #[0x937ffc23, 0xca030025, 0xca030007, 0xeb0300e0, 0xda0300a1, 0xd65f03c0]
#guard (unaryWords "  v9 = iabs v1" (absCode (.x 0))).isNone

private def overflowWords (op : String) (ops : List MInst) : Option (Array (BitVec 32)) := do
  let [p] := (Clif.parseFile ("function %overflow_demo(i128, i128) -> i128, i8 system_v {\n" ++
    s!"block0(v1: i128, v8: i128):\n  v9, v11 = {op} v1, v8\n  return v9, v11\n" ++ "}\n")).funcs | none
  let f ← p.func.toOption
  let fa ← (emit ops).toOption
  let c ← checkOverflow f fa
  pure c.machine.bin.words

private def adcs := MInst.aluRRR .adcS .size64 (.x 1) (.x 1) (.x 3)
private def sbcs := MInst.aluRRR .sbcS .size64 (.x 1) (.x 1) (.x 3)
private def setcc := MInst.cset (.x 2)

#guard overflowWords "sadd_overflow" [adds, adcs, setcc .vs] == some #[0xab020000, 0xba030021, 0x9a9f77e2, 0xd65f03c0]
#guard overflowWords "ssub_overflow" [subs, sbcs, setcc .vs] == some #[0xeb020000, 0xfa030021, 0x9a9f77e2, 0xd65f03c0]
#guard overflowWords "uadd_overflow" [adds, adcs, setcc .hs] == some #[0xab020000, 0xba030021, 0x9a9f37e2, 0xd65f03c0]
#guard overflowWords "usub_overflow" [subs, sbcs, setcc .lo] == some #[0xeb020000, 0xfa030021, 0x9a9f27e2, 0xd65f03c0]

#guard (overflowWords "uadd_overflow" [adds, adc, setcc .hs]).isNone
#guard (overflowWords "sadd_overflow" [adds, adcs, setcc .hs]).isNone
#guard (overflowWords "usub_overflow" [subs, sbcs, setcc .hs]).isNone
#guard (overflowWords "sadd_overflow" [adds, adcs, .aluRRR .addS .size64 (.x 9) (.x 9) (.x 10), setcc .vs]).isNone
#guard (overflowWords "sadd_overflow" [adds, adcs, .mov .size64 (.x 8) (.x 9), setcc .vs]).isSome

end E2E.I128Arith
