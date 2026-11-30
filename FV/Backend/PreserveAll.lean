import FV.Backend.Lowering.Stock
import FV.Backend.RegallocPerEdgeDriver

namespace Backend.PreserveAll

/-- Used only after resolving every ordinary call in the source class's body to
    an explicit PreserveAll signature. Exceptional calls keep their own rule. -/
private def clobbers : MInst → List Reg
  | .call _ => []
  | i => i.clobbers

private def calls (vc : VCode) : Option (List Nat) := do
  let #[b] := vc.blocks | none
  let mut arities := []
  for i in b.insts do
    match i with
    | .call info =>
      let .reg _ := info.dest | none
      guard (info.defs.isEmpty)
      arities := info.uses.length :: arities
    | .tryCall .. => none
    | _ => pure ()
  pure arities.reverse

/-- The ordinary checked allocation transfers fixed return definitions even when
    the modified ABI does not clobber registers. The restricted straight-line
    route shares the exact policy passed to regalloc2. -/
private def check (vc : VCode) (rf : RFunc) : Except String Unit := do
  let (succs, preds) ← vc.cfg
  let #[b] := vc.blocks | throw "expected one block"
  let #[items] := rf.blocks | throw "expected one allocated block"
  unless succs[0]!.isEmpty && preds[0]!.isEmpty && b.params.isEmpty do
    throw "expected no edge or parameter moves"
  let size := 128 + 2 * rf.spillSlots
  let c : CheckCtx := { vc, succs, rf, size }
  let mut a := entryState size
  let mut next := 0
  for item in items do
    unless next < b.insts.size do throw "allocation item after return"
    match item with
    | .move src dst => a ← c.stepMove "preserve-all move" src dst a
    | .op k locs =>
      unless k == next do throw "allocation instruction order differs"
      let i := b.insts[k]!
      let ops ← i.operands
      match i with
      | .call _ =>
        let gone := clobbers i
        c.checkStatic "preserve-all call" ops locs gone
        let pairs := (ops.zip locs).toList
        for (o, l) in atPos pairs .use .early do needs "preserve-all call" a l (.vreg o.vreg)
        a := defineAll a (atPos pairs .def .early)
        for (o, l) in atPos pairs .use .late do needs "preserve-all call" a l (.vreg o.vreg)
        a := defineAll (clobberAll a gone) (atPos pairs .def .late)
      | _ => a ← c.stepOp "preserve-all instruction" i ops locs a
      next := next + 1
  unless next == b.insts.size do throw "allocation omits instructions"

/-- An allocation proposal for the checked PreserveAll artifact route. The
    caller supplies the ordered arities from its resolved source certificate;
    the emitted artifact must be checked before it can be published. -/
def candidate (alloc : Allocator) (f : Clif.Function) (sourceCalls : List Nat) : IO (Option (VCode × AFunc)) := do
  let .regalloc2 bin env := alloc | return none
  let .ok selected := Stock.lower f | return none
  let .ok prepared := prepareCheckedAt selected.code selected.edgeArgs | return none
  unless calls prepared.code == some sourceCalls do return none
  let outputs ← runLeanRegallocAtWithClobbers clobbers bin env #[prepared]
  return do
    let rs ← outputs.toOption
    let r ← rs[0]?.bind Except.toOption
    let rf ← r.oracle.toOption
    let _ ← (check prepared.code rf).toOption
    let af ← (lowerRFunc prepared.code rf).toOption
    pure (prepared.code, af)

end Backend.PreserveAll
