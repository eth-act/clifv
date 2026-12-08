/-
Definitional closure of a module's Boolean certificates (plan step 5.1 of #1290: which modules a
certificate needs, so it can move to a `<M>Check.lean` without the selector hubs).

usage: lake env lean --run scripts/shake/CertRefs.lean <out.json> <Module>

A certificate is a theorem of the module whose statement is `b = true` (`decide +kernel`,
`native_decide`). Starting from the constants of the certificates' statements, the closure follows
the types and values of definitions, opaques, instances, inductives, constructors and recursors and
the types of theorems, through FV/FVTest/Corpus constants only: what the kernel may unfold to check
the certificates, and every constant that must be in scope to state them. Writes
{"module": M, "certs": [...], "closure": {constant: module}, "owners": [...]}.
-/
import Lean
open Lean

def internal (m : Name) : Bool := m.getRoot == `FV || m.getRoot == `FVTest || m.getRoot == `Corpus

def isCert (ty : Expr) : Bool :=
  match ty.consumeMData.getAppFnArgs with
  | (``Eq, #[_, _, rhs]) => rhs.isConstOf ``Bool.true
  | _ => false

def main (args : List String) : IO UInt32 := do
  let [outPath, modStr] := args | throw <| .userError "usage: CertRefs.lean <out.json> <Module>"
  let mod := modStr.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod }] {} (loadExts := false)
  let some idx := env.header.moduleNames.idxOf? mod | throw <| .userError s!"{mod} not loaded"
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!)
  let mut certs : Array Name := #[]
  let mut todo : Array Name := #[]
  for ci in env.header.moduleData[idx]!.constants do
    if ci matches .thmInfo _ && isCert ci.type then
      certs := certs.push ci.name
      todo := todo ++ ci.type.getUsedConstants
  let mut seen : NameHashSet := {}
  let mut closure : Array (Name × Name) := #[]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some m := modOf c | continue
    unless internal m do continue
    if m != mod then closure := closure.push (c, m)
    let some ci := env.find? c | continue
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .thmInfo _ => pure ()
    | _ => if let some v := ci.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    match ci with
    | .inductInfo i => todo := todo ++ i.ctors.toArray
    | _ => pure ()
  let owners := closure.foldl (fun (s : NameHashSet) (_, m) => s.insert m) {}
  let str (n : Name) := Json.str (toString n)
  let obj := Json.mkObj [("module", str mod), ("certs", Json.arr (certs.map str)),
    ("closure", Json.mkObj (closure.toList.map fun (c, m) => (toString c, str m))),
    ("owners", Json.arr (owners.toArray.map str |>.qsort (·.compress < ·.compress)))]
  IO.FS.writeFile outPath obj.compress
  return 0
