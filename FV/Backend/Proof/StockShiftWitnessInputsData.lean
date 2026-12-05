import FV.Backend.Proof.StockShiftRecordValues
import FV.Backend.Proof.LowerValueRelations
namespace Backend.Stock.Proof.ScalarShift.Witness
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
def wide (ty : Clif.Ty) : Bool := ty == .i64
def rootIndex (literal : Bool) : Nat := if literal then 1 else 0
def instruction (kind : Kind) (ty : Clif.Ty) : Clif.Inst := .binary kind.cop ty 7 31
def function (kind : Kind) (ty : Clif.Ty) (literal : Bool) : Clif.Function := {
  name := "stock_shift_values"
  sig := {
    params := (if literal then [⟨ty,.none,.normal⟩] else [⟨ty,.none,.normal⟩,⟨.i64,.none,.normal⟩])
    returns := [⟨ty,.none,.normal⟩]
    callConv := some .systemV }
  blocks := [{id := 0,params := (if literal then [(7,ty)] else [(7,ty),(31,.i64)]),body :=
    (if literal then [⟨[31],.iconst .i64 (BitVec.ofNat 64 273)⟩] else []) ++ [⟨[100],instruction kind ty⟩],term := .ret [100]}] }
def built (kind : Kind) (ty : Clif.Ty) (literal : Bool) : Ctx × Array (Nat × Nat) × State :=
  (Stock.buildCtx (function kind ty literal)).toOption.getD (sinkCtx,#[],sinkState)
def frame (kind : Kind) (ty : Clif.Ty) (literal : Bool) : Clif.Frame := {
  func := function kind ty literal,regs := fun x => if x = 7 then some (.ofInt ty (-91)) else
    if x = 31 then some (.ofInt .i64 273) else none,
  slots := [],body := [⟨[100],instruction kind ty⟩],term := .ret [100] }
def regs (ty : Clif.Ty) (literal : Bool) (n : Nat) : CV :=
  if n = 192 then BitVec.ofNat 128 (2^100+(Clif.Val.ofInt ty (-91)).bits.toNat)
  else if n = 193 then (if literal then 0 else BitVec.ofNat 128 (2^112+273)) else 0
def demand (literal : Bool) : Array Nat :=
  let ds := (Array.replicate 101 0).modify 7 (·+1) |>.modify 100 (·+1)
  if literal then ds else ds.modify 31 (·+1)
def sourceKey (info : IInfo) := (info.clif,info.results)
def ctxKey (ctx : Ctx) := (ctx.insts.map sourceKey,ctx.valTy,ctx.valDef,ctx.valReg)
theorem scope (kind : Kind) (ty : Clif.Ty) (literal : Bool)
    (supported : ty = .i8 ∨ ty = .i16 ∨ ty = .i32 ∨ ty = .i64) : LowerScope (function kind ty literal) :=
  lowerScope_of (by cases kind <;> cases literal <;> rcases supported with rfl | rfl | rfl | rfl <;> decide +kernel)
section Runs
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm
def observedReport (kind : Kind) (ty : Clif.Ty) (literal : Bool) : Option Bool :=
(Stock.lower (function kind ty literal)).toOption.map (fun result =>
      decide (aliasNum result.final.alias 192 = 192) && decide (aliasNum result.final.alias 193 = 193) && result.blockScans.toList.any (fun event =>
        decide (ctxKey event.ctx = ctxKey (built kind ty literal).1) && event.output.records.any (fun record =>
          record.inst == rootIndex literal && decide (record.output.state.demand = demand literal) &&
          record.output.step.any (fun step => step.decision == .emitted && decide (step.rules.getLast? = some (kind.rule (wide ty)).id)))))

end Runs

end Backend.Stock.Proof.ScalarShift.Witness
