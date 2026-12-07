import FV.E2E.BinCheck
import FV.E2E.DeadCleanupLinkCheck
import FV.Link.Layout

/-! The closed executable witness's inputs, which `dead-cleanup-generate` uses: `le`, `strtab`,
`placeholder`, `fixture`, `spec`, `file0`. The checks and theorems are in
`FVTest/Link/DeadCleanupWitness.lean`. -/
namespace E2E.DeadCleanupExecutableWitness
set_option autoImplicit false
open E2E E2E.LinkCheck Link Backend

def le (v w : Nat) : List UInt8 := (List.range w).map fun i => UInt8.ofNat (v >>> (8 * i))

/-- The string table of `ns` (a leading NUL, each name NUL-terminated) and each name's offset. -/
def strtab (ns : List String) : List UInt8 × List Nat :=
  ns.foldl (fun (t, os) n => (t ++ n.toUTF8.toList ++ [0], os ++ [t.length])) ([0], [])

/-- A static AArch64 executable with one read-only executable `PT_LOAD` segment, `n` zero bytes
at address `R` (file offset 4096), and a symbol table with the symbols `syms` (section index
`SHN_ABS`). -/
def placeholder (R n : Nat) (syms : List (String × Nat)) : ByteArray :=
  let (st, os) := strtab (syms.map (·.1))
  let symtab := List.replicate 24 0 ++ (syms.zip os).flatMap fun ((_, v), o) =>
    le o 4 ++ [0x10, 0] ++ le 0xfff1 2 ++ le v 8 ++ le 0 8
  let symOff := 4096 + n
  let strOff := symOff + symtab.length
  let shOff := strOff + st.length
  let shdr (ty off size link ent : Nat) : List UInt8 :=
    le 0 4 ++ le ty 4 ++ le 0 8 ++ le 0 8 ++ le off 8 ++ le size 8 ++ le link 4 ++ le 0 4 ++
      le 8 8 ++ le ent 8
  let ident : List UInt8 := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0
  let ehdr := ident ++ le 2 2 ++ le 183 2 ++ le 1 4 ++ le R 8 ++ le 64 8 ++ le shOff 8 ++ le 0 4 ++
    le 64 2 ++ le 56 2 ++ le 1 2 ++ le 64 2 ++ le 3 2 ++ le 0 2
  let phdr := le 1 4 ++ le 5 4 ++ le 4096 8 ++ le R 8 ++ le R 8 ++ le n 8 ++ le n 8 ++ le 65536 8
  ⟨(ehdr ++ phdr ++ List.replicate (4096 - 120) 0 ++ List.replicate n 0 ++ symtab ++ st ++
    List.replicate 64 0 ++ shdr 2 symOff symtab.length 2 24 ++ shdr 3 strOff st.length 0 0).toArray⟩


def fixture : FnInput :=
  { clif := "function %cleanup_unused() {\nblock0:\n v0 = iconst.i64 17\n return\n}\n", ra := "{}" }

def spec : LinkSpec :=
  { funcs := [fixture], names := [fixture.func.name],
    sizes := [(getOk (pipeCleanupT fixture.func fixture.k 0 (raJ fixture.ra fixture.j))).fb.words.size],
    outside := [], symNames := [], R := 0x1000000 }

def file0 : ByteArray :=
  placeholder spec.R spec.size (spec.addrs.map fun p => (BinCheck.symName p.1, p.2))

end E2E.DeadCleanupExecutableWitness
