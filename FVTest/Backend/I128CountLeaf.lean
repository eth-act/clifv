import FV.E2E.I128CountLeaf

namespace E2E.I128Count

open Backend

private def source (op : String) : Option Clif.Function := do
  let [p] := (Clif.parseFile ("function %wide_count(i128) -> i128 fast {\n" ++
    s!"block0(v19: i128):\n  v51 = {op} v19\n  return v51\n" ++ "}\n")).funcs | none
  p.func.toOption

private def emit (ops : List MInst) : Except String FnAsm :=
  let a : AFunc :=
    { name := "wide_count", frameSize := 0, slotBase := 0, frame := false,
      blocks := #[(0, ([AInst.prologue] ++ ops.map AInst.inst ++ [AInst.epilogueRet]).toArray)] }
  emitFunc 4 a

private def lead : List MInst :=
  [.bitRR .clz .size64 (.x 3) (.x 1), .bitRR .clz .size64 (.x 5) (.x 0),
   .aluRRImmShift .lsr .size64 (.x 7) (.x 3) 6, .aluRRRR .mAdd .size64 (.x 0) (.x 5) (.x 7) (.x 3),
   .movWide .movZ (.x 1) ⟨0, 0⟩ .size64]

private def trail : List MInst :=
  [.bitRR .rbit .size64 (.x 3) (.x 0), .bitRR .rbit .size64 (.x 5) (.x 1),
   .bitRR .clz .size64 (.x 7) (.x 3), .bitRR .clz .size64 (.x 9) (.x 5),
   .aluRRImmShift .lsr .size64 (.x 11) (.x 7) 6,
   .aluRRRR .mAdd .size64 (.x 0) (.x 9) (.x 11) (.x 7), .movWide .movZ (.x 1) ⟨0, 0⟩ .size64]

private def admitted (op : String) (code : List MInst) : Option (Array (BitVec 32)) := do
  let f ← source op
  let fa ← (emit code).toOption
  let a ← check f fa
  pure a.machine.bin.words

#guard admitted "clz" lead == some #[0xdac01023, 0xdac01005, 0xd346fc67, 0x9b070ca0, 0xd2800001, 0xd65f03c0]
#guard admitted "ctz" trail == some #[0xdac00003, 0xdac00025, 0xdac01067, 0xdac010a9,
  0xd346fceb, 0x9b0b1d20, 0xd2800001, 0xd65f03c0]

-- The loads of the two CLZ operands commute, and the temporary register numbers are not pinned.
#guard (admitted "clz"
  [.bitRR .clz .size64 (.x 6) (.x 0), .bitRR .clz .size64 (.x 4) (.x 1),
   .aluRRImmShift .lsr .size64 (.x 8) (.x 4) 6,
   .aluRRRR .mAdd .size64 (.x 0) (.x 6) (.x 8) (.x 4), .movWide .movZ (.x 1) ⟨0, 0⟩ .size64]).isSome

#guard (admitted "clz" trail).isNone
#guard (admitted "ctz" lead).isNone
#guard (admitted "clz" (lead.take 4)).isNone
#guard (admitted "clz" (lead.take 2 ++ [.aluRRImmShift .lsr .size64 (.x 7) (.x 3) 5] ++ lead.drop 3)).isNone
#guard (admitted "popcnt" lead).isNone

end E2E.I128Count
