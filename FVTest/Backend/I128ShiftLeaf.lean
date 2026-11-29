import FV.E2E.I128ShiftLeaf

namespace E2E.I128Shift

open Backend

private def source (ty params body : String) : Option Clif.Function := do
  let [p] := (Clif.parseFile (s!"function %shift_demo({params}) -> {ty} fast " ++ "{\n" ++
    body ++ "\n  return v31\n}\n")).funcs | none
  p.func.toOption

private def emit (ops : List MInst) : Except String FnAsm :=
  let a : AFunc :=
    { name := "shift_demo", frameSize := 0, slotBase := 0, frame := false,
      blocks := #[(0, ([AInst.prologue] ++ ops.map AInst.inst ++ [AInst.epilogueRet]).toArray)] }
  emitFunc 4 a

private def words (f : Option Clif.Function) (ops : List MInst) : Option (Array (BitVec 32)) := do
  let f ← f
  let fa ← (emit ops).toOption
  let c ← check f fa
  pure c.machine.bin.words

private def wide : Option Clif.Function := source "i128" "i128, i16"
  "block0(v23: i128, v12: i16):\n  v31 = ishl v23, v12"

private def narrow : Option Clif.Function := source "i8" "i8, i64, i64"
  "block0(v23: i8, v12: i64, v22: i64):\n  v30 = iconcat v12, v22\n  v31 = sshr v23, v30"

private def shl : List MInst :=
  [.aluRRR .lsl .size64 (.x 4) (.x 0) (.x 2), .aluRRR .lsl .size64 (.x 6) (.x 1) (.x 2),
   .aluRRR .orrNot .size32 (.x 8) .xzr (.x 2), .aluRRImmShift .lsr .size64 (.x 10) (.x 0) 1,
   .aluRRR .lsr .size64 (.x 12) (.x 10) (.x 8), .aluRRR .orr .size64 (.x 14) (.x 6) (.x 12),
   .aluRRImmLogic .andS .size64 .xzr (.x 2) ⟨64, .size64⟩,
   .csel (.x 0) .xzr (.x 4) .ne, .csel (.x 1) (.x 4) (.x 14) .ne]

private def asr : List MInst :=
  [.extend (.x 4) (.x 0) true 8 32, .aluRRImmLogic .and .size32 (.x 6) (.x 1) ⟨7, .size32⟩,
   .aluRRR .asr .size32 (.x 0) (.x 4) (.x 6)]

#guard words wide shl == some #[0x9ac22004, 0x9ac22026, 0x2a2203e8, 0xd341fc0a, 0x9ac8254c,
  0xaa0c00ce, 0xf27a005f, 0x9a8413e0, 0x9a8e1081, 0xd65f03c0]
#guard words narrow asr == some #[0x13001c04, 0x12000826, 0x1ac62880, 0xd65f03c0]

-- Independent calculations can be scheduled in a different order.
#guard (words wide ((shl.drop 1).take 1 ++ shl.take 1 ++ shl.drop 2)).isSome
-- CSEL must not depend on arbitrary entry flags or test the wrong amount register.
#guard (words wide (shl.take 6 ++ shl.drop 7)).isNone
#guard (words wide (shl.take 6 ++ [.aluRRImmLogic .andS .size64 .xzr (.x 1) ⟨64, .size64⟩] ++ shl.drop 7)).isNone
-- The sign extension, physical amount register, and narrow mask all matter.
#guard (words narrow (.extend (.x 4) (.x 0) false 8 32 :: asr.drop 1)).isNone
#guard (words narrow (asr.take 1 ++ [.aluRRImmLogic .and .size32 (.x 6) (.x 2) ⟨7, .size32⟩] ++ asr.drop 2)).isNone

end E2E.I128Shift
