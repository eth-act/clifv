import FV.E2E.I128ConcatSplit

namespace E2E.I128SplitLeaf.Concat
open Backend

private def words (ret : String) (body : List Line := []) : Option (Array (BitVec 32)) := do
  let [p] := (Clif.parseFile ("function %roundtrip(i64, i64) -> i64, i64 system_v {
block3(v12: i64, v17: i64):
  v23 = iconcat v12, v17
  v41, v42 = isplit v23
  return " ++ ret ++ "
}")).funcs | none
  let lines := (.label (.block 3) :: (body ++ [.ins .ret])).toArray
  let fa : FnAsm := { name := "roundtrip", k := 3, lines, size := 4 * (body.length + 1), traps := [] }
  let c ← check (← p.func.toOption) fa
  return c.bin.words

#guard words "v41, v42" == some #[0xd65f03c0]
#guard (words "v42, v41").isNone
#guard (words "v41, v42" [.ins (.mov true (.x 0) (.x 1))]).isNone

end E2E.I128SplitLeaf.Concat
