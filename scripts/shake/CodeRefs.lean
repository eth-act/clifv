/-
Code modules of an executable (scripts/exe-closure.py).

usage: lake env lean --run scripts/shake/CodeRefs.lean <out.json> <RootModule>

Writes {"root": RootModule, "codeModules": [...], "codeDecls": [...], "modules": [...]}:
`codeDecls` are the IR declarations of FV/FVTest/Corpus modules reachable from the root module's
`main` (callees and partial applications in IR bodies, transitively, as collected by
`Lean.IR.collectUsedDecls`; `implemented_by`/`extern` targets are IR callees too),
`codeModules` the modules that define them, and `modules` the root's whole FV/FVTest/Corpus
import closure in the built tree. Inlined and specialized definitions leave no IR reference, so
`codeModules` is a lower bound of the modules the executable's code needs; the constants that
`codeDecls` mention (scripts/shake/Refs.lean) cover those.
-/
import Lean
open Lean IR

def internal (m : Name) : Bool := m.getRoot == `FV || m.getRoot == `FVTest || m.getRoot == `Corpus

/-- Module of a constant; compiler-generated names without a module (`_boxed`, …) use the module
of their longest prefix that has one. -/
partial def modOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]?
  | none => match n with
    | .str p _ | .num p _ => if p.isAnonymous then none else modOf env p
    | .anonymous => none

def sortedJson (s : Array Name) : Json :=
  Json.arr <| (s.map toString |>.qsort (· < ·)).map Json.str

def main (args : List String) : IO UInt32 := do
  let [outPath, root] := args | throw <| .userError "usage: CodeRefs.lean <out.json> <RootModule>"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root.toName }] {} (loadExts := false)
  let mut seen : NameHashSet := {}
  let mut todo : Array Name := #[`main]
  let mut missing := 0
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match findEnvDecl env n with
    | none => missing := missing + 1
    | some d =>
      for u in collectUsedDecls env [d] do
        unless seen.contains u do todo := todo.push u
  let mut mods : NameHashSet := {}
  let mut decls : Array Name := #[]
  for n in seen.toList do
    if let some m := modOf env n then
      if internal m then
        mods := mods.insert m
        decls := decls.push n
  let all := env.header.moduleNames.filter internal
  let out := Json.mkObj [("root", Json.str root), ("codeModules", sortedJson mods.toArray),
    ("codeDecls", sortedJson decls), ("modules", sortedJson all)]
  IO.FS.writeFile outPath (out.pretty ++ "\n")
  IO.println s!"{root}: {seen.size} IR decls reachable ({missing} without IR), {mods.size} code modules, {all.size} imported modules"
  return 0
