import FV.E2E.IreduceLeaf

/-!
The frozen `reduce.clif` and `i128-ireduce.clif` artifacts have a single `ret` for
the 8-, 16- and 32-bit reductions. The older legalized 64-bit artifact also emits
an identity `orr`; this is correct but not byte-identical with stock's single `ret`.
-/

namespace E2E.IreduceLeaf

open Backend

private def fixture (ty : String) (operand : Nat := 17) : Option Clif.Function := do
  let [f] := (Clif.parseFile (s!"function %narrow_argument(i128) -> {ty} fast " ++ "{\n" ++
    s!"block0(v17: i128):\n  v42 = ireduce.{ty} v{operand}\n  return v42\n" ++ "}")).funcs | none
  f.func.toOption

private def emit (op : Option MInst := none) : Except String FnAsm :=
  let instructions := op.toList.map AInst.inst
  let allocated : AFunc :=
    { name := "narrow_argument", frameSize := 0, frame := false, slotBase := 0,
      blocks := #[(0, ([AInst.prologue] ++ instructions ++ [AInst.epilogueRet]).toArray)] }
  emitFunc 3 allocated

private def accepts (ty : String) (words : Array (BitVec 32)) (op : Option MInst := none) : Bool :=
  ((do
    let f ← fixture ty
    let fa ← (emit op).toOption
    let a ← check f fa
    pure (a.machine.bin.words == words)) : Option Bool).getD false

private def rejects (ty : String) (operand : Nat := 17) (op : Option MInst := none) : Bool :=
  ((do
    let f ← fixture ty operand
    let fa ← (emit op).toOption
    pure (check f fa).isNone) : Option Bool).getD false

#guard accepts "i8" #[0xd65f03c0]
#guard accepts "i16" #[0xd65f03c0]
#guard accepts "i32" #[0xd65f03c0]
#guard accepts "i64" #[0xd65f03c0]
#guard accepts "i64" #[0xaa000000, 0xd65f03c0] (some (.aluRRR .orr .size64 (.x 0) (.x 0) (.x 0)))
#guard rejects "i128"
#guard rejects "i32" 42
#guard rejects "i32" 17 (some (.aluRRR .orr .size64 (.x 0) (.x 1) (.x 1)))

end E2E.IreduceLeaf
