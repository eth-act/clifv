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

private def wideRotate : Option Clif.Function := source "i128" "i128, i128"
  "block0(v23: i128, v12: i128):\n  v31 = rotl v23, v12"

private def smallRotate : Option Clif.Function := source "i8" "i8, i128"
  "block0(v23: i8, v12: i128):\n  v31 = rotl v23, v12"

private def rol128 : List MInst :=
  [.movWide .movZ (.x 4) ⟨128, 0⟩ .size64, .aluRRR .sub .size64 (.x 6) (.x 4) (.x 2),
   .aluRRR .lsl .size64 (.x 8) (.x 0) (.x 2), .aluRRR .lsl .size64 (.x 10) (.x 1) (.x 2),
   .aluRRR .orrNot .size32 (.x 12) .xzr (.x 2), .aluRRImmShift .lsr .size64 (.x 14) (.x 0) 1,
   .aluRRR .lsr .size64 (.x 3) (.x 14) (.x 12), .aluRRR .orr .size64 (.x 4) (.x 10) (.x 3),
   .aluRRImmLogic .andS .size64 .xzr (.x 2) ⟨64, .size64⟩,
   .csel (.x 3) .xzr (.x 8) .ne, .csel (.x 2) (.x 8) (.x 4) .ne,
   .aluRRR .lsr .size64 (.x 4) (.x 0) (.x 6), .aluRRR .lsr .size64 (.x 0) (.x 1) (.x 6),
   .aluRRR .orrNot .size32 (.x 5) .xzr (.x 6), .aluRRImmShift .lsl .size64 (.x 1) (.x 1) 1,
   .aluRRR .lsl .size64 (.x 1) (.x 1) (.x 5), .aluRRR .orr .size64 (.x 1) (.x 4) (.x 1),
   .aluRRImmLogic .andS .size64 .xzr (.x 6) ⟨64, .size64⟩,
   .csel (.x 4) (.x 0) (.x 1) .ne, .csel (.x 1) .xzr (.x 0) .ne,
   .aluRRR .orr .size64 (.x 0) (.x 3) (.x 4), .aluRRR .orr .size64 (.x 1) (.x 2) (.x 1)]

private def rol8 : List MInst :=
  [.aluRRR .sub .size32 (.x 4) .xzr (.x 2), .extend (.x 6) (.x 0) false 8 32,
   .aluRRImmLogic .and .size32 (.x 8) (.x 4) ⟨7, .size32⟩,
   .aluRRImm12 .sub .size32 (.x 10) (.x 8) ⟨8, false⟩, .aluRRR .sub .size32 (.x 12) .xzr (.x 10),
   .aluRRR .lsr .size32 (.x 14) (.x 6) (.x 8), .aluRRR .lsl .size32 (.x 0) (.x 6) (.x 12),
   .aluRRR .orr .size32 (.x 0) (.x 0) (.x 14)]

#guard words wideRotate rol128 == some #[0xd2801004, 0xcb020086, 0x9ac22008, 0x9ac2202a,
  0x2a2203ec, 0xd341fc0e, 0x9acc25c3, 0xaa030144, 0xf27a005f, 0x9a8813e3, 0x9a841102,
  0x9ac62404, 0x9ac62420, 0x2a2603e5, 0xd37ff821, 0x9ac52021, 0xaa010081, 0xf27a00df,
  0x9a811004, 0x9a8013e1, 0xaa040060, 0xaa010041, 0xd65f03c0]
#guard words smallRotate rol8 == some #[0x4b0203e4, 0x53001c06, 0x12000888, 0x5100210a,
  0x4b0a03ec, 0x1ac824ce, 0x1acc20c0, 0x2a0e0000, 0xd65f03c0]

-- A valid subtraction need not compute the complement of the incoming rotate amount.
#guard (words wideRotate
  (rol128.take 1 ++ [.aluRRR .sub .size64 (.x 6) (.x 4) (.x 1)] ++ rol128.drop 2)).isNone
#guard (words smallRotate rol8.tail).isNone

private def shiftedExtension : Option Clif.Function := source "i64" "i32, i128"
  "block0(v23: i32, v12: i128):\n  v28 = sshr v23, v12\n  v31 = sextend.i64 v28"

private def asrExtend (signed : Bool) : List MInst :=
  [.aluRRR .asr .size32 (.x 5) (.x 0) (.x 2), .extend (.x 0) (.x 5) signed 32 64]

#guard words shiftedExtension (asrExtend true) == some #[0x1ac22805, 0x93407ca0, 0xd65f03c0]
#guard (words shiftedExtension (asrExtend false)).isNone

private def swappedRotate : Option Clif.Function := source "i128" "i16, i128"
  "block0(v23: i16, v12: i128):\n  v31 = rotl v12, v23"

private def swappedRol128 : List MInst :=
  [.movWide .movZ (.x 4) ⟨128, 0⟩ .size64, .aluRRR .sub .size64 (.x 6) (.x 4) (.x 0),
   .aluRRR .lsl .size64 (.x 8) (.x 2) (.x 0), .aluRRR .lsl .size64 (.x 10) (.x 3) (.x 0),
   .aluRRR .orrNot .size32 (.x 12) .xzr (.x 0), .aluRRImmShift .lsr .size64 (.x 14) (.x 2) 1,
   .aluRRR .lsr .size64 (.x 1) (.x 14) (.x 12), .aluRRR .orr .size64 (.x 4) (.x 10) (.x 1),
   .aluRRImmLogic .andS .size64 .xzr (.x 0) ⟨64, .size64⟩,
   .csel (.x 1) .xzr (.x 8) .ne, .csel (.x 5) (.x 8) (.x 4) .ne,
   .aluRRR .lsr .size64 (.x 4) (.x 2) (.x 6), .aluRRR .lsr .size64 (.x 2) (.x 3) (.x 6),
   .aluRRR .orrNot .size32 (.x 0) .xzr (.x 6), .aluRRImmShift .lsl .size64 (.x 3) (.x 3) 1,
   .aluRRR .lsl .size64 (.x 0) (.x 3) (.x 0), .aluRRR .orr .size64 (.x 0) (.x 4) (.x 0),
   .aluRRImmLogic .andS .size64 .xzr (.x 6) ⟨64, .size64⟩,
   .csel (.x 0) (.x 2) (.x 0) .ne, .csel (.x 2) .xzr (.x 2) .ne,
   .aluRRR .orr .size64 (.x 0) (.x 1) (.x 0), .aluRRR .orr .size64 (.x 1) (.x 5) (.x 2)]

#guard words swappedRotate swappedRol128 == some #[0xd2801004, 0xcb000086, 0x9ac02048, 0x9ac0206a,
  0x2a2003ec, 0xd341fc4e, 0x9acc25c1, 0xaa010144, 0xf27a001f, 0x9a8813e1, 0x9a841105,
  0x9ac62444, 0x9ac62462, 0x2a2603e0, 0xd37ff863, 0x9ac02060, 0xaa000080, 0xf27a00df,
  0x9a801040, 0x9a8213e2, 0xaa000020, 0xaa0200a1, 0xd65f03c0]
#guard (words swappedRotate rol128).isNone

end E2E.I128Shift
