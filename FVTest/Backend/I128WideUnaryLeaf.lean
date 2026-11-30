import FV.E2E.I128WideUnaryLeaf

namespace E2E.I128WideUnary
open Backend

private def words (op : String) (kind : Kind) (change : Line → Line := id) : Option (Array (BitVec 32)) := do
  let [p] := (Clif.parseFile ("function %count_demo(i128) -> i128 fast {
block7(v42: i128):
  v63 = " ++ op ++ " v42
  return v63
}")).funcs | none
  let lines := (.label (.block 7) :: (kind.code.map change ++ [.ins .ret])).toArray
  let fa : FnAsm := { name := "count_demo", k := 3, lines, size := 4 * (kind.code.length + 1), traps := [] }
  let c ← check (← p.func.toOption) fa
  return c.bin.words

#guard words "cls" .signCount == some #[0xdac01403, 0xdac01425, 0xca200027, 0xd37ffce9, 0x9b09246b,
  0xf100fcbf, 0x9a9f016e, 0x8b0501c0, 0xd2800001, 0xd65f03c0]
#guard words "popcnt" .population == some #[0x9e670004, 0x4e181c24, 0x4e205887, 0x4e31b8f0, 0x0e013e00,
  0xd2800001, 0xd65f03c0]
#guard (words "clz" .signCount).isNone
#guard (words "cls" .signCount (fun | .ins (.csel d a b .eq) tr => .ins (.csel d a b .ne) tr | l => l)).isNone
#guard (words "popcnt" .population
  (fun | .ins (.movToVec sz d s 1) tr => .ins (.movToVec sz d s 0) tr | l => l)).isNone
#guard (words "popcnt" .population
  (fun | .ins (.cnt .size8x16 d s) tr => .ins (.cnt .size8x8 d s) tr | l => l)).isNone

end E2E.I128WideUnary
