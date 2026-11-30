import FV.Backend.Proof.DriverCheck
import FV.Backend.RegallocCheck

/-!
# Unused instructions are not lowered (Cranelift's skip)

Cranelift lowers each block bottom-up and does not lower an instruction without lowering side
effects none of whose results the code lowered so far uses (`machinst/lower.rs`
`lower_clif_block`, `is_any_inst_result_needed`). Examples: the `icmp` whose boolean a
`brif`/`select` rule recomputes from the compared values (`lower.isle`
`lower_branch (brif (maybe_uextend (icmp ...)))`), the `ishl` a `bor` rule folds into a shifted
operand, an `iconst` only a folded immediate uses.

`skipDead f vc` deletes the segments of such statements from `lowerFunction f`'s VCode `vc`:

* a statement is a candidate if it is `skippable` and its segment is not empty;
* a candidate is kept if a vreg its segment writes is read by kept code (code outside the
  candidates, the branch arguments, the kept candidates): a backward fixpoint, Cranelift's demand;
* the other candidates' segments are deleted (`deleteWith`, with the mask `skipMask`), and the
  result is accepted only if `deleteCheck` holds: no kept instruction or branch argument reads a
  vreg that a deleted instruction writes, every block keeps its last instruction, and the CFG is
  unchanged. Otherwise `skipDead` returns `vc`.

Cranelift's argument setup does the same for the entry block's parameters: `gen_arg_setup`
(`machinst/lower.rs`) emits nothing for a parameter whose `ValueUseState` is `Unused`. The only
code `lowerFunction` emits for a parameter is the load of a stack-passed one (`entryLoadOf`), so
`skipMask` also deletes the load of a stack-passed parameter without a CLIF use (`preMask`,
`irUsedB`, #586). Unlike the statements' demand, this is a property of the CLIF function alone:
Cranelift counts the uses by every instruction, lowered or not.

The proof (`FV/Backend/Proof/LowerSimSkip.lean`) is at the CLIF level: a deleted statement is pure,
so the driver simulation steps over it without running any code; the entry code runs without the
deleted loads, whose vregs nothing reads.
-/

namespace Backend.Proof.Driver
open Backend

/-- The statements whose lowering is left out when nothing reads their results: Cranelift's
instructions without lowering side effects (`has_lowering_side_effect`, `inst_predicates.rs`)
among the driver's pure, non-trapping ones (`pureInst` without the float operations, whose
conversions trap). -/
def skippable : Clif.Inst → Bool
  | .iconst .. | .unary .. | .binary .. | .icmp .. | .extend .. | .ireduce .. | .select ..
  | .stackAddr .. => true
  | _ => false

/-- Ordinary loads with no trap code; `atomicLoad` is excluded even when flagged `notrap`. -/
def notrapLoadInst : Clif.Inst → Bool
  | .load _ _ fl _ _ => fl.notrap
  | _ => false

/-- The existing skip policy, optionally extended to ordinary `notrap` loads. -/
def skipAllowed (includeNotrap : Bool) (i : Clif.Inst) : Bool :=
  if includeNotrap then skippable i || notrapLoadInst i else skippable i

/-- The vregs an instruction reads (`vuseNums`). -/
def useNums (m : MInst) : List Nat :=
  match m.operands with
  | .ok ops => (ops.toList.filter (·.kind == .use)).map (·.vreg)
  | .error _ => []

/-- The vregs an instruction writes (`vdefs`). -/
def defNums (m : MInst) : List Nat :=
  match m.operands with
  | .ok ops => (ops.toList.filter (·.kind == .def)).map (·.vreg)
  | .error _ => []

/-! ## Deleting instructions -/

/-- The instructions of `ms` at the `true` positions of `mask`. -/
def maskKeep (mask : List Bool) (ms : List MInst) : List MInst :=
  (ms.zip mask).filterMap fun (m, k) => if k then some m else none

/-- `vc` with the instructions of every block `b` masked by `mask b`. -/
def deleteWith (vc : VCode) (mask : Nat → List Bool) : VCode :=
  { vc with blocks := vc.blocks.mapIdx fun b vb =>
      { vb with insts := (maskKeep (mask b) vb.insts.toList).toArray } }

/-- The vregs the deleted instructions write. -/
def deadDefs (vc : VCode) (mask : Nat → List Bool) : List Nat :=
  vc.blocks.toList.zipIdx.flatMap fun (vb, b) =>
    (vb.insts.toList.zip (mask b)).flatMap fun (m, k) => if k then [] else defNums m

/-- Both CFGs compute and are equal. -/
def cfgSame (vc vc' : VCode) : Bool :=
  match vc.cfg, vc'.cfg with
  | .ok x, .ok y => x == y
  | _, _ => false

/-- An instruction the deletion may remove: not the entry's `args` pseudo-instruction and not a
GOT load (the code of a `skippable` statement contains neither; the completeness facts of the
pipeline keep both in place). -/
def skipDel : MInst → Bool
  | .args _ | .loadExtNameGot .. => false
  | _ => true

/-- **The deletion check**: every mask fits its block and keeps the block's last instruction,
every deleted instruction is `skipDel`, no kept instruction and no branch argument reads a vreg a
deleted instruction writes, and the CFG is unchanged. -/
def deleteCheck (vc : VCode) (mask : Nat → List Bool) : Bool :=
  let dead := deadDefs vc mask
  (vc.blocks.toList.zipIdx.all fun (vb, b) =>
    (mask b).length == vb.insts.size &&
    (vb.insts.size == 0 || (mask b).getLast? == some true) &&
    ((vb.insts.toList.zip (mask b)).all fun (m, k) =>
      if k then (useNums m).all (!dead.contains ·) else skipDel m) &&
    vb.branchArgs.toList.all fun r => match vregNum r with
      | .ok n => !dead.contains n
      | .error _ => true) &&
  cfgSame (deleteWith vc mask) vc

/-- `deleteCheck` with each block's mask computed once (`deleteCheck` asks `mask b` four times
per block, and each `skipMask` call re-walks the block) and the dead vregs as a hash set
(`deleteCheck_eq_fast`). -/
def deleteCheckFast (vc : VCode) (mask : Nat → List Bool) : Bool :=
  let ms : Array (List Bool) := Array.ofFn (n := vc.blocks.size) fun b => mask b.1
  let mask' : Nat → List Bool := fun b => if h : b < ms.size then ms[b] else mask b
  let dead : Std.HashSet Nat := Std.HashSet.ofList (deadDefs vc mask')
  (vc.blocks.toList.zipIdx.all fun (vb, b) =>
    (mask' b).length == vb.insts.size &&
    (vb.insts.size == 0 || (mask' b).getLast? == some true) &&
    ((vb.insts.toList.zip (mask' b)).all fun (m, k) =>
      if k then (useNums m).all (!dead.contains ·) else skipDel m) &&
    vb.branchArgs.toList.all fun r => match vregNum r with
      | .ok n => !dead.contains n
      | .error _ => true) &&
  cfgSame (deleteWith vc mask') vc

/-- The compiler runs `deleteCheckFast` in place of `deleteCheck`. -/
@[csimp] theorem deleteCheck_eq_fast : @deleteCheck = @deleteCheckFast := by
  funext vc mask
  have hm : ∀ b, (if h : b < (Array.ofFn (n := vc.blocks.size) fun i => mask i.1).size then
      (Array.ofFn (n := vc.blocks.size) fun i => mask i.1)[b] else mask b) = mask b := by
    intro b
    split <;> simp
  unfold deleteCheckFast
  simp only [hm, Std.HashSet.contains_ofList]
  rfl

/-! ## Which statements to skip -/

/-- `seg f R bl b j` from block `b`'s CLIF block `oB = f.blocks[b]?` and record `oL = bl[b]?`
(the same match): the skip's sweeps look both up once per block instead of once per statement
(`f.blocks` and `bl` are lists, so `seg` costs `b` steps; statements × blocks in all). -/
def segAt (R : Reg → Reg) (oB : Option Clif.Block) (oL : Option BLow) (j : Nat) : List MInst :=
  match oB, oL with
  | some B, some L =>
    match B.body[j]?, L.sl[j]? with
    | some stm, some sl => (sl.st'.emitted.toList ++ extraOf stm.results sl.rss).map (·.mapRegs R)
    | _, _ => []
  | _, _ => []

/-- `tseg R bl b` from block `b`'s record `oL = bl[b]?` (the same match). -/
def tsegAt (R : Reg → Reg) (oL : Option BLow) : List MInst :=
  match oL with
  | some L => (fixTry L.tl L.tst'.emitted.toList).map (·.mapRegs R)
  | none => []

section
variable (f : Clif.Function) (R : Reg → Reg) (bl : List BLow) (vc : VCode)

/-- **`v` has a CLIF use**: it is an operand of an instruction or of a terminator (branch
arguments included) of `f`, or the `sret` parameter the epilogue returns. This is Cranelift's
`ValueUseState` other than `Unused` (`compute_use_states`, `machinst/lower.rs`: one use per
`inst_values` of every instruction, and the implicit use of the `sret` parameter). -/
def irUsedB (v : Clif.ValueId) : Bool :=
  (sretRet f).contains v || f.blocks.any fun B =>
    (termArgs B.term).contains v || B.body.any fun s => (instArgs s.inst).contains v

/-- **The mask of the entry code** `pre f R b` (block 0 only): the `args` pseudo-instruction is
kept, the load of a stack-passed parameter is kept iff the parameter has a CLIF use (`irUsedB`;
Cranelift's `gen_arg_setup` skips a parameter that is `Unused`). -/
def preMask (b : Nat) : List Bool :=
  match b, f.blocks[b]? with
  | 0, some B =>
    true :: (entryParams f B).filterMap fun q => (entryLoadOf R q).map fun _ => irUsedB f q.1.1.1
  | _, _ => []

/-- **The mask of block `b`**: the entry code as `preMask` says, the segments of the statements
not in `drop`, and the terminator's code are kept; a block without a CLIF block (an edge block)
is kept whole. -/
def skipMask (drop : Nat → Nat → Bool) (b : Nat) : List Bool :=
  match f.blocks[b]? with
  | some B =>
    preMask f R b ++
      ((List.range B.body.length).map fun j =>
        List.replicate (seg f R bl b j).length (!drop b j)).flatten ++
      List.replicate (tseg R bl b).length true
  | none => List.replicate ((vc.blocks[b]?.map (·.insts.size)).getD 0) true

/-- `skipMask` with block `b`'s CLIF block and record looked up once (`skipMask_eq_fast`). -/
def skipMaskFast (drop : Nat → Nat → Bool) (b : Nat) : List Bool :=
  let oB := f.blocks[b]?
  let oL := bl[b]?
  match oB with
  | some B =>
    preMask f R b ++
      ((List.range B.body.length).map fun j =>
        List.replicate (segAt R oB oL j).length (!drop b j)).flatten ++
      List.replicate (tsegAt R oL).length true
  | none => List.replicate ((vc.blocks[b]?.map (·.insts.size)).getD 0) true

/-- The compiler runs `skipMaskFast` in place of `skipMask`. -/
@[csimp] theorem skipMask_eq_fast : @skipMask = @skipMaskFast := rfl

/-- A statement that may be skipped: its block, index, the vregs its segment writes and reads. -/
structure SkipCand where
  b : Nat
  j : Nat
  defs : List Nat
  uses : List Nat

/-- The candidates, last block and last statement first (Cranelift's bottom-up order). -/
def skipCands (includeNotrap : Bool := false) : List SkipCand :=
  ((List.range f.blocks.length).flatMap fun b => match f.blocks[b]? with
    | some B => (List.range B.body.length).filterMap fun j =>
      let ms := seg f R bl b j
      match B.body[j]? with
      | some stm => if skipAllowed includeNotrap stm.inst && !ms.isEmpty then
          some ⟨b, j, ms.flatMap defNums, ms.flatMap useNums⟩ else none
      | none => none
    | none => []).reverse

/-- `skipCands` with each block's CLIF block and record looked up once (`skipCands_eq_fast`). -/
def skipCandsFast (includeNotrap : Bool := false) : List SkipCand :=
  ((List.range f.blocks.length).flatMap fun b =>
    let oB := f.blocks[b]?
    let oL := bl[b]?
    match oB with
    | some B => (List.range B.body.length).filterMap fun j =>
      let ms := segAt R oB oL j
      match B.body[j]? with
      | some stm => if skipAllowed includeNotrap stm.inst && !ms.isEmpty then
          some ⟨b, j, ms.flatMap defNums, ms.flatMap useNums⟩ else none
      | none => none
    | none => []).reverse

/-- The compiler runs `skipCandsFast` in place of `skipCands`. -/
@[csimp] theorem skipCands_eq_fast : @skipCands = @skipCandsFast := rfl

/-- The vregs the code outside the candidates reads: the entry code, the other statements'
segments, the terminators' code, the edge blocks, and every branch argument. -/
def fixedUses (cands : List SkipCand) : Std.HashSet Nat :=
  let cs : Std.HashSet (Nat × Nat) := Std.HashSet.ofList (cands.map fun c => (c.b, c.j))
  let isCand (b j : Nat) : Bool := cs.contains (b, j)
  let code : List MInst := (List.range vc.blocks.size).flatMap fun b =>
    match f.blocks[b]? with
    | some B => pre f R b ++ ((List.range B.body.length).flatMap fun j =>
        if isCand b j then [] else seg f R bl b j) ++ tseg R bl b
    | none => ((vc.blocks[b]?.map (·.insts.toList)).getD [])
  let args : List Nat := vc.blocks.toList.flatMap fun vb =>
    vb.branchArgs.toList.filterMap fun r => match vregNum r with
      | .ok n => some n
      | .error _ => none
  Std.HashSet.ofList (code.flatMap useNums ++ args)

/-- `fixedUses` with each block's CLIF block and record looked up once (`fixedUses_eq_fast`). -/
def fixedUsesFast (cands : List SkipCand) : Std.HashSet Nat :=
  let cs : Std.HashSet (Nat × Nat) := Std.HashSet.ofList (cands.map fun c => (c.b, c.j))
  let isCand (b j : Nat) : Bool := cs.contains (b, j)
  let code : List MInst := (List.range vc.blocks.size).flatMap fun b =>
    let oB := f.blocks[b]?
    let oL := bl[b]?
    match oB with
    | some B => pre f R b ++ ((List.range B.body.length).flatMap fun j =>
        if isCand b j then [] else segAt R oB oL j) ++ tsegAt R oL
    | none => ((vc.blocks[b]?.map (·.insts.toList)).getD [])
  let args : List Nat := vc.blocks.toList.flatMap fun vb =>
    vb.branchArgs.toList.filterMap fun r => match vregNum r with
      | .ok n => some n
      | .error _ => none
  Std.HashSet.ofList (code.flatMap useNums ++ args)

/-- The compiler runs `fixedUsesFast` in place of `fixedUses`. -/
@[csimp] theorem fixedUses_eq_fast : @fixedUses = @fixedUsesFast := rfl

/-- One pass over the pending candidates: a candidate whose segment writes a needed vreg is kept
and its reads become needed. Returns the needed set, the still pending candidates (in order) and
whether a candidate was kept. -/
def keepPass (need : Std.HashSet Nat) (cands : List SkipCand) :
    Std.HashSet Nat × List SkipCand × Bool :=
  let (need, rest, changed) := cands.foldl (fun (need, rest, changed) c =>
    if c.defs.any need.contains then (c.uses.foldl (·.insert ·) need, rest, true)
    else (need, c :: rest, changed)) (need, [], false)
  (need, rest.reverse, changed)

/-- Passes until no candidate is kept (at most one per candidate). -/
def keepFix : Nat → Std.HashSet Nat → List SkipCand → List SkipCand
  | 0, _, cands => cands
  | fuel + 1, need, cands =>
    let (need, rest, changed) := keepPass need cands
    if changed then keepFix fuel need rest else rest

/-- The statements to skip, as a set of `(b, j)` (built once by `skipDeadImpl`). -/
def skipDropSet (includeNotrap : Bool := false) : Std.HashSet (Nat × Nat) :=
  let cands := skipCands f R bl includeNotrap
  let dropped := keepFix (cands.length + 1) (fixedUses f R bl vc cands) cands
  Std.HashSet.ofList (dropped.map fun c => (c.b, c.j))

/-- The statements to skip, as a table `drop b j`. -/
def skipDrops : Nat → Nat → Bool :=
  fun b j => (skipDropSet f R bl vc).contains (b, j)

end
/-- Keep a proposed deletion only for statements admitted by the source policy. -/
def skipAtUsing (includeNotrap : Bool) (f : Clif.Function)
    (drop : Nat → Nat → Bool) (b j : Nat) : Bool :=
  drop b j && match f.blocks[b]? with
    | some B => match B.body[j]? with
      | some stm => skipAllowed includeNotrap stm.inst
      | none => false
    | none => false

/-- `skipAt f drop b j`: `drop b j`, for a `skippable` statement. -/
def skipAt (f : Clif.Function) (drop : Nat → Nat → Bool) : Nat → Nat → Bool :=
  skipAtUsing false f drop

/-- **The skip of unused statements** on `lowerFunction f`'s VCode `vc` (the lowering re-run as
`lowerCheck` runs it); `vc` itself if the lowering does not re-run or the deletion check fails. -/
def skipDead (f : Clif.Function) (vc : VCode) : VCode :=
  match buildCtx f with
  | .error _ => vc
  | .ok (ctx, _, st0) =>
    match lowBlocks f (stmtCall ctx) (termCallF ctx) (tryCallF ctx) 0 f.blocks st0
        f.blocks.length with
    | none => vc
    | some bl =>
      let R := renOf (gnAt (gnTable st0.nextVreg (aliasOf f bl)))
      let mask := skipMask f R bl vc (skipAt f (skipDrops f R bl vc))
      if deleteCheck vc mask then deleteWith vc mask else vc

/-- The executable skip (optionally including ordinary `notrap` loads). The set of skipped
statements is built once. Lean compiles the function-valued `skipDrops` at its full arity, so in
`skipDead` every `drop b j` query rebuilt the candidates and the fixpoint: quadratic in the
statements, hours on corpus/clif-regress/large_frame.clif (9,000 statements in one block). The
lowering is re-run with records without class arrays (`lowBlocksLite`, #1057: the full records
take statements × vregs memory), which the skip does not read (`skipDropSet_lite`,
`skipMask_lite`). -/
def skipDeadImplUsing (includeNotrap : Bool) (f : Clif.Function) (vc : VCode) : VCode :=
  match buildCtx f with
  | .error _ => vc
  | .ok (ctx, _, st0) =>
    match lowBlocksLite f (stmtCall ctx) (termCallF ctx) (tryCallF ctx) 0 f.blocks st0
        f.blocks.length with
    | none => vc
    | some bl =>
      let R := renOf (gnAt (gnTable st0.nextVreg (aliasOf f bl)))
      let tbl := skipDropSet f R bl vc includeNotrap
      let mask := skipMask f R bl vc (skipAtUsing includeNotrap f fun b j => tbl.contains (b, j))
      if deleteCheck vc mask then deleteWith vc mask else vc

/-- The legacy skip executable (`skipDead_eq_impl`). -/
def skipDeadImpl (f : Clif.Function) (vc : VCode) : VCode :=
  skipDeadImplUsing false f vc

/-- The optional stock skip: the same checked deletion, also allowing ordinary `notrap` loads.
The default compiler continues to use `skipDead`. -/
def skipDeadNotrap (f : Clif.Function) (vc : VCode) : VCode :=
  skipDeadImplUsing true f vc

theorem skipDropSet_lite (f : Clif.Function) (R : Reg → Reg) (bl : List BLow) (vc : VCode)
    (includeNotrap : Bool := false) :
    skipDropSet f R (bl.map liteBL) vc includeNotrap = skipDropSet f R bl vc includeNotrap := by
  unfold skipDropSet skipCands fixedUses
  rw [seg_lite, tseg_lite]

theorem skipMask_lite (f : Clif.Function) (R : Reg → Reg) (bl : List BLow) (vc : VCode)
    (drop : Nat → Nat → Bool) : skipMask f R (bl.map liteBL) vc drop = skipMask f R bl vc drop := by
  unfold skipMask
  rw [seg_lite, tseg_lite]

@[csimp] theorem skipDead_eq_impl : @skipDead = @skipDeadImpl := by
  funext f vc
  unfold skipDead skipDeadImpl skipDeadImplUsing
  cases buildCtx f with
  | error _ => rfl
  | ok r =>
    obtain ⟨ctx, _, st0⟩ := r
    simp only [lowBlocksLite_eq]
    cases lowBlocks f (stmtCall ctx) (termCallF ctx) (tryCallF ctx) 0 f.blocks st0
      f.blocks.length with
    | none => rfl
    | some bl =>
      simp only [Option.map_some, aliasOf_lite, skipDropSet_lite, skipMask_lite]
      rfl

end Backend.Proof.Driver
