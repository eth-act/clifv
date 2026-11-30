import FV.E2E.I128CmpExtend

namespace E2E.I128CmpExtend
open Backend

private def words (ty ret cc : String) (code : List Line) : Option (Array (BitVec 32)) := do
  let [p] := (Clif.parseFile (s!"function %cmp_widen({ty}, {ty}) -> {ret} fast " ++ "{\n" ++
    s!"block3(v12: {ty}, v13: {ty}):\n  v38 = icmp {cc} v12, v13\n  v52 = uextend.{ret} v38\n  return v52\n" ++
    "}\n")).funcs | none
  let lines := (.label (.block 3) :: (code ++ [.ins .ret])).toArray
  let fa : FnAsm := { name := "cmp_widen", k := 3, lines, size := 4 * (code.length + 1), traps := [] }
  let a ← check (← p.func.toOption) fa
  return a.bin.words

private def fromPair : List Line := I128Cmp.body .ult
private def toPair : List Line := [.ins (.aluRRR .subS false .xzr (.x 0) (.x 1)),
  .ins (.cset (.x 6) .eq), .ins (.bfm .uBfm false (.x 0) (.x 6) 0 7),
  .ins (.movWide .movZ true (.x 1) ⟨0, 0⟩)]

#guard words "i128" "i32" "ult" fromPair == some #[0xeb02001f, 0xfa03003f, 0x9a9f27e0, 0xd65f03c0]
#guard words "i32" "i128" "eq" toPair == some #[0x6b01001f, 0x9a9f17e6, 0x53001cc0, 0xd2800001, 0xd65f03c0]
#guard (words "i128" "i32" "ule" fromPair).isNone
#guard (words "i32" "i128" "eq" (toPair.take 3)).isNone
#guard (words "i32" "i128" "eq" (toPair.take 2 ++ [.ins (.bfm .uBfm false (.x 0) (.x 7) 0 7)] ++ toPair.drop 3)).isNone

end E2E.I128CmpExtend
