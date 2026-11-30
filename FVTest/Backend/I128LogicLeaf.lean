import FV.E2E.I128LogicLeaf

/-!
The eight scalar i128 logic shapes in `isa/aarch64/bitops.clif` also cover the seven
integer logic leaves in the i128 runtests. Check the stock words from the actual emitter;
use unrelated source names and value IDs so name- or ID-dependent checks cannot pass.
-/

namespace E2E.I128Logic

open Backend

private def source (params : String) (body : String) : Option Clif.Function := do
  let [f] := (Clif.parseFile ("function %logic_leaf(" ++ params ++ ") -> i128 fast {\n" ++ body ++ "}\n")).funcs
    | none
  f.func.toOption

private def unary : Option Clif.Function :=
  source "i128" "block0(v15: i128):\n  v23 = bnot v15\n  return v23\n"

private def binary (op : String) (rhsNot : Bool := false) (outNot : Bool := false) : Option Clif.Function :=
  source "i128, i128" ("block0(v15: i128, v19: i128):\n" ++
    (if rhsNot then "  v21 = bnot v19\n" else "") ++
    s!"  v23 = {op} v15, v{if rhsNot then 21 else 19}\n" ++
    (if outNot then "  v24 = bnot v23\n  return v24\n" else "  return v23\n"))

private def emit (ops : List MInst) : Except String FnAsm :=
  let allocated : AFunc :=
    { name := "logic_leaf", frameSize := 0, slotBase := 0, frame := false,
      blocks := #[(0, ([AInst.prologue] ++ ops.map AInst.inst ++ [AInst.epilogueRet]).toArray)] }
  emitFunc 7 allocated

private def paired (op : ALUOp) : List MInst :=
  [.aluRRR op .size64 (.x 0) (.x 0) (.x 2), .aluRRR op .size64 (.x 1) (.x 1) (.x 3)]

private def accepts (f : Option Clif.Function) (ops : List MInst) (words : Array (BitVec 32)) : Bool :=
  ((do
    let f ← f
    let fa ← (emit ops).toOption
    let result ← check f fa
    pure (result.machine.bin.words == words)) : Option Bool).getD false

private def rejects (f : Option Clif.Function) (ops : List MInst) : Bool :=
  ((do
    let f ← f
    let fa ← (emit ops).toOption
    pure (check f fa).isNone) : Option Bool).getD false

#guard accepts unary [.aluRRR .orrNot .size64 (.x 0) .xzr (.x 0),
  .aluRRR .orrNot .size64 (.x 1) .xzr (.x 1)] #[0xaa2003e0, 0xaa2103e1, 0xd65f03c0]
#guard accepts (binary "band") (paired .and) #[0x8a020000, 0x8a030021, 0xd65f03c0]
#guard accepts (binary "bor") (paired .orr) #[0xaa020000, 0xaa030021, 0xd65f03c0]
#guard accepts (binary "bxor") (paired .eor) #[0xca020000, 0xca030021, 0xd65f03c0]
#guard accepts (binary "band" true) (paired .andNot) #[0x8a220000, 0x8a230021, 0xd65f03c0]
#guard accepts (binary "bor" true) (paired .orrNot) #[0xaa220000, 0xaa230021, 0xd65f03c0]
#guard accepts (binary "bxor" true) (paired .eorNot) #[0xca220000, 0xca230021, 0xd65f03c0]
#guard accepts (binary "bxor" false true) (paired .eorNot) #[0xca220000, 0xca230021, 0xd65f03c0]

-- Scheduling the high result first and reversing each XOR's operands is immaterial.
#guard accepts (binary "bxor")
  [.aluRRR .eor .size64 (.x 1) (.x 3) (.x 1), .aluRRR .eor .size64 (.x 0) (.x 2) (.x 0)]
  #[0xca010061, 0xca000040, 0xd65f03c0]

#guard accepts (source "i128, i128, i128, i128"
  "block0(v0: i128, v1: i128, v2: i128, v3: i128):\n  v4 = bxor v0, v3\n  return v4\n")
  [.aluRRR .eor .size64 (.x 0) (.x 0) (.x 6), .aluRRR .eor .size64 (.x 1) (.x 1) (.x 7)]
  #[0xca060000, 0xca070021, 0xd65f03c0]

private def reversal : Option Clif.Function :=
  source "i128" "block0(v15: i128):\n  v23 = bitrev v15\n  return v23\n"

private def reversePair : List MInst :=
  [.mov .size64 (.x 6) (.x 1), .bitRR .rbit .size64 (.x 1) (.x 0),
    .bitRR .rbit .size64 (.x 0) (.x 6)]

#guard accepts reversal reversePair #[0xaa0103e6, 0xdac00001, 0xdac000c0, 0xd65f03c0]
#guard rejects reversal [.bitRR .rbit .size64 (.x 1) (.x 1), .bitRR .rbit .size64 (.x 0) (.x 0)]
#guard accepts (source "i128" "block0(v15: i128):\n  v23 = bitrev v15\n  v42 = bitrev v23\n  return v42\n")
  [] #[0xd65f03c0]

#guard rejects (binary "band" true) (paired .and)
#guard rejects (binary "band") [.aluRRR .and .size64 (.x 0) (.x 0) (.x 2),
  .aluRRR .and .size64 (.x 1) (.x 1) (.x 2)]
#guard rejects (binary "band") (.aluRRR .and .size64 (.x 19) (.x 0) (.x 0) :: paired .and)
#guard rejects (binary "band") [.aluRRR .and .size32 (.x 0) (.x 0) (.x 2),
  .aluRRR .and .size64 (.x 1) (.x 1) (.x 3)]
#guard rejects (binary "iadd") (paired .and)

private def identityCast : Option Clif.Function :=
  source "i128" "block0(v17: i128):\n  v29 = bitcast.i128 v17\n  return v29\n"

#guard accepts identityCast [] #[0xd65f03c0]
#guard rejects identityCast reversePair

private def selectBody : Option Clif.Function := source "i128, i128, i128"
  "block0(v13: i128, v17: i128, v25: i128):\n  v31 = bitselect v13, v17, v25\n  return v31\n"

private def selectRegs (offMask : ALUOp) : List MInst :=
  [.aluRRR .and .size64 (.x 7) (.x 2) (.x 0), .aluRRR .and .size64 (.x 9) (.x 3) (.x 1),
   .aluRRR offMask .size64 (.x 11) (.x 4) (.x 0), .aluRRR offMask .size64 (.x 13) (.x 5) (.x 1),
   .aluRRR .orr .size64 (.x 0) (.x 7) (.x 11), .aluRRR .orr .size64 (.x 1) (.x 9) (.x 13)]

#guard accepts selectBody (selectRegs .andNot)
  #[0x8a000047, 0x8a010069, 0x8a20008b, 0x8a2100ad, 0xaa0b00e0, 0xaa0d0121, 0xd65f03c0]
#guard rejects selectBody (selectRegs .and)

end E2E.I128Logic
