import FV.Backend.Proof.DriverCheckCI
import FV.Backend.Proof.InstScopeTF

/-!
# The validator over a context with masked float `call_indirect`s (#419 slice B)

`lowerFunction` lowers in `buildCtxL f`: `buildCtx f`, or, where that fails on a function with an
extern outside `sigEB`, `buildCtxM f`, whose float `call_indirect`s (a declared signature that is
not `sigIntB`) are masked statements: `clif := none`, the `CallIndirect` data
`floatCallIndData`, the statement's results and result types, and no `valDef` for the results.

`lowerCheckTCM f vc`: the validator `lowerCheckTCF` checks on such a function (the `buildCtx`
failure branch of `lowerCheckTCF`, `DriverCheckCF.lean`). It is `lowerCheckTCF`'s check over
`buildCtxM f` with
* `stmtOkM` for `stmtOk`: a statement's slot holds its CLIF instruction, or is masked
  (`maskedOk`: no CLIF instruction, the data `floatCallIndData` gives, the result types);
* `ctxFactsOkM`: the context facts the simulation takes from `buildCtx` on the other branch
  (`storesTyped_of_buildCtx`, `fmaNegYFree_of_buildCtx`, `termIntPos_of_functionETCF`,
  `calleeIntPos_of_functionETCF`), decided on the context: a float `store`'s value has a float
  type, no `fma`'s second operand is defined by an `fneg`, the integer-position operands of the
  terminators other than `try_call`/`try_call_indirect` and the callee of a `try_call_indirect`
  have integer types.
-/

namespace Backend.Proof.Driver

open Backend Backend.Proof

/-- **A masked float `call_indirect` slot** (`buildCtxM`): no CLIF instruction, the data
`floatCallIndData` gives the statement, the statement's result types. -/
def maskedOk (f : Clif.Function) (info : IInfo) (stm : Clif.Stmt) : Bool :=
  info.clif.isNone && (floatCallIndData f stm.inst == some info.data) &&
    (match stm.inst.resultTypes (fun r => (f.extern? r).map (·.sig)) (f.sigDecls.lookup ·) with
      | some tys => decide (info.resTys = tys.map CTy.ofClif)
      | none => false)

/-- `stmtOk` where the slot may be a masked float `call_indirect` (`maskedOk`). -/
def stmtOkM (f : Clif.Function) (ctx : Ctx) (st0 : LState) (gn : Nat → Nat) (ii : Nat)
    (stm : Clif.Stmt) (sl : SLow) : Bool :=
  (match ctx.insts[ii]? with
    | some info => (decide (info.clif = some stm.inst) || maskedOk f info stm) &&
        decide (info.results = stm.results)
    | none => false) &&
  sl.st.emitted.isEmpty && decide (st0.nextVreg ≤ sl.st.nextVreg) &&
  (stm.results.zip sl.rss).all fun (r, rs) => match rs with
    | [.vreg out _] => decide (gn r = gn out)
    | _ => true

/-- `blockOkT` with `stmtOkM`. -/
def blockOkTM (f : Clif.Function) (vc : VCode) (ctx : Ctx) (st0 : LState) (R : Reg → Reg)
    (gn : Nat → Nat) (bl : List BLow) (bi : Nat) (B : Clif.Block) (L : BLow) : Bool :=
  match vc.blocks[bi]? with
  | none => false
  | some vb =>
    decide (L.sl.length = B.body.length) &&
    (List.range B.body.length).all (fun j => match B.body[j]?, L.sl[j]? with
      | some stm, some sl => stmtOkM f ctx st0 gn (L.start + j) stm sl
      | _, _ => false) &&
    L.tst.emitted.isEmpty && decide (st0.nextVreg ≤ L.tst.nextVreg) &&
    decide (vb.insts.toList = preT f ctx R bi ++
      ((List.range B.body.length).map (segT f ctx R bl bi)).flatten ++ tseg R bl bi) &&
    !(tseg R bl bi).isEmpty &&
    decide (vb.params = (if bi = 0 then #[] else (B.params.map fun p => vregOf ctx p.1).toArray)) &&
    decide (vb.branchArgs = (match B.term with
      | .jump bc => (bc.args.map fun a => R (vregOf ctx a)).toArray
      | _ => #[])) &&
    succOkT f vc ctx R B L &&
    (match ctx.insts[L.start + B.body.length]? with
      | some info => info.data == .op .unit && info.results.isEmpty && info.resTys.isEmpty &&
          info.clif.isNone
      | none => false)

/-- `shapeOkTF` with `blockOkTM`. -/
def shapeOkTFM (f : Clif.Function) (vc : VCode) (ctx : Ctx) (st0 : LState) (gn : Nat → Nat)
    (bl : List BLow) : Bool :=
  (ctxOkT f ctx && instScopeOkFLO ctx) && decide (ctx.valReg.size ≤ st0.nextVreg) &&
  f.blocks.all (fun B => B.params.all fun p => decide (gn p.1 = p.1)) &&
  decide (bl.length = f.blocks.length) && decide (f.blocks.length ≤ vc.blocks.size) &&
  (List.range vc.blocks.size).all (fun l => match vc.blocks[l]? with
    | some vb => decide (vb.label = l)
    | none => true) &&
  ((List.range f.blocks.length).all fun bi => match f.blocks[bi]?, bl[bi]? with
    | some B, some L => blockOkTM f vc ctx st0 (renOf gn) gn bl bi B L
    | _, _ => false) &&
  decide (st0.nextVreg ≤ f.freshValue)

/-- **The context facts of a masked context, decided** (`ctxFactsOkM_sound`): a float `store`'s
value has a float type (`StoresTyped`), no `fma`'s second operand is an `fneg`'s result
(`FmaNegYFree`), the integer-position operands of the terminators other than the `try_call`s
and `try_call_indirect`s are integers (`TermIntPos`), a `try_call_indirect`'s callee is an
integer. -/
def ctxFactsOkM (f : Clif.Function) (ctx : Ctx) : Bool :=
  ctx.insts.toList.all (fun info => match info.clif with
    | some (.store _ ty _ x _ _) =>
      !ty.isFloat || (match ctx.valueType? x with
        | some t => tyIn [.float 32, .float 64] t
        | none => true)
    | some (.float .fma _ [_, y, _]) =>
      (match ctx.defClif? y with
        | some (.float .fneg _ [_]) => false
        | _ => true)
    | _ => true) &&
  f.blocks.all fun B => match B.term with
    | .tryCall .. => true
    | .tryCallIndirect c _ _ => intPosOk ctx c
    | t => (Compile.termIntOperands t).all (intPosOk ctx)

/-- **The validator on a function with masked float `call_indirect`s** (#419 slice B):
`lowerCheckTCF`'s checks over `buildCtxM f` (with `shapeOkTFM` and `ctxFactsOkM`), for a function
with an extern outside `sigEB` (`buildCtxL`'s guard). -/
def lowerCheckTCM (f : Clif.Function) (vc : VCode) : Bool :=
  if f.externs.all (sigEB ·.2.sig) then false else
  match buildCtxM f with
  | .error _ => false
  | .ok (ctx, _, st0) =>
    match lowBlocksCI f ctx (stmtCall ctx) (termCallF ctx) (tryCallF ctx) 0 f.blocks st0
        f.blocks.length with
    | none => false
    | some bl =>
      let gn := gnAt (gnTable st0.nextVreg (aliasOf f bl))
      shapeOkTFM f vc ctx st0 gn bl && ctxFactsOkM f ctx && certOk f ctx st0 gn bl (inFix f ctx gn) &&
        brIdxOk f ctx &&
        ((f.blocks.any (·.term.isTry) || !vc.hasTryCall) && (hasTls f || !vc.hasTls)) &&
        (callsStackOkB f vc.outgoing && entryOkBT f)

end Backend.Proof.Driver
