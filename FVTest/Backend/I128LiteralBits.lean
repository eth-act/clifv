import FV.E2E.I128LiteralBits

namespace E2E.I128LiteralBits
open Backend

private def src (compare : String) : Option Clif.Function := do
  let [f] := (Clif.parseFile ("function %literal_test() -> i8 system_v {
block2:
  v17 = iconst.i64 0
  v20 = iconst.i64 1
  v31 = iconcat v17, v20
  v42 = bitrev v31
  v45 = iconst.i64 -9223372036854775808
  v51 = iconcat v45, v17
  v63 = icmp " ++ compare ++ " v42, v51
  return v63
}")).funcs | none
  f.func.toOption

private def native (alter : Insn → Insn := id) (cond : Cond := .eq) : FnAsm :=
  let ins := [.movWide .movZ true (.x 6) ⟨0, 0⟩, alter (.movWide .movZ true (.x 7) ⟨1, 0⟩),
    .bitRR .rbit true (.x 5) (.x 6), .bitRR .rbit true (.x 7) (.x 7),
    .movWide .movZ true (.x 6) ⟨32768, 3⟩, .movWide .movZ true (.x 8) ⟨0, 0⟩,
    .aluRRR .subS true .xzr (.x 7) (.x 6), .ccmp true (.x 5) (.x 8) ⟨false, false, false, false⟩ .eq,
    .cset (.x 0) cond, .ret]
  { name := "literal_test", k := 19, lines := (.label (.block 2) :: ins.map (fun i => .ins i)).toArray,
    size := 4 * ins.length, traps := [] }

private def verify (op : String) (fa : FnAsm) : Option (BitVec 8 × Array (BitVec 32)) := do
  let checked ← check (← src op) fa
  return (checked.source.result, checked.machine.bin.words)

#guard verify "eq" (native id) == some (1, #[0xd2800006, 0xd2800027, 0xdac000c5, 0xdac000e7,
  0xd2f00006, 0xd2800008, 0xeb0600ff, 0xfa4800a0, 0x9a9f17e0, 0xd65f03c0])
#guard (verify "ne" (native (cond := .ne))).map Prod.fst == some 0
#guard (verify "eq" (native (cond := .ne))).isNone
#guard (verify "eq" (native (fun _ => .movk true (.x 7) ⟨1, 0⟩))).isNone
#guard (verify "eq" (native (fun _ => .bitRR .rbit true (.x 7) (.x 0)))).isNone
#guard (verify "eq" (native (fun _ => .movWide .movZ true (.x 7) ⟨2, 0⟩))).isNone

end E2E.I128LiteralBits
