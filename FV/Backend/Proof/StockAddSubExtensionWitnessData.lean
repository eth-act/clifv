import FV.Backend.Proof.StockAddSubAllSourceValues
import FV.Backend.Proof.LowerValueRelations
namespace Backend.Stock.Proof.ScalarAddSub.ExtensionWitness
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
inductive Kind where
  | addRight | addLeft | subRight
  deriving DecidableEq
def Kind.subtract : Kind → Bool | .subRight => true | _ => false
def Kind.left : Kind → Bool | .addLeft => true | _ => false
def Kind.cop (kind : Kind) : Clif.BinaryOp := if kind.subtract then .isub else .iadd
def Kind.rule (kind : Kind) : Rule := extendRule kind.subtract kind.left
def instruction (kind : Kind) (ty src : Clif.Ty) (signed : Bool) : Clif.Inst :=
  .binary kind.cop ty (if kind.left then 63 else 7) (if kind.left then 7 else 63)
def function (kind : Kind) (ty src : Clif.Ty) (signed : Bool) : Clif.Function := {
  name := "stock_addsub_extension_complete"
  sig := {params := [⟨ty,.none,.normal⟩,⟨src,.none,.normal⟩],returns := [⟨ty,.none,.normal⟩],callConv := some .systemV}
  blocks := [{id := 0,params := [(7,ty),(31,src)],body := [⟨[63],.extend (if signed then .sextend else .uextend) ty 31⟩,
    ⟨[100],instruction kind ty src signed⟩],term := .ret [100]}] }
def built (kind : Kind) (ty src : Clif.Ty) (signed : Bool) : Ctx × Array (Nat × Nat) × State :=
  (Stock.buildCtx (function kind ty src signed)).toOption.getD (sinkCtx,#[],sinkState)
def extendedBits (ty src : Clif.Ty) (signed : Bool) : BitVec ty.width :=
  if signed then Clif.Sem.sextend ty.width (BitVec.ofInt src.width (-5))
  else Clif.Sem.uextend ty.width (BitVec.ofInt src.width (-5))
def frame (kind : Kind) (ty src : Clif.Ty) (signed : Bool) : Clif.Frame := {
  func := function kind ty src signed
  regs := fun x => if x = 7 then some (.ofInt ty 7) else if x = 31 then some (.ofInt src (-5)) else if x = 63 then some ⟨ty,extendedBits ty src signed⟩ else none
  slots := [],body := [⟨[100],instruction kind ty src signed⟩],term := .ret [100] }
def regs (ty src : Clif.Ty) (n : Nat) : CV := if n = 192 then BitVec.ofNat 128 (2^100+2^ty.width+7) else if n = 193 then BitVec.ofNat 128 (2^100+2^src.width+(BitVec.ofInt src.width (-5)).toNat) else 0
def demand : Array Nat := (Array.replicate 101 0).modify 7 (·+1) |>.modify 31 (·+1) |>.modify 100 (·+1)
def sourceKey (info : IInfo) := (info.clif,info.results)
def ctxKey (ctx : Ctx) := (ctx.insts.map sourceKey,ctx.valTy,ctx.valDef,ctx.valReg)
def Supported (ty src : Clif.Ty) :=
  (ty = .i16 ∧ src = .i8) ∨ (ty = .i32 ∧ src = .i8) ∨ (ty = .i32 ∧ src = .i16) ∨
  (ty = .i64 ∧ src = .i8) ∨ (ty = .i64 ∧ src = .i16) ∨ (ty = .i64 ∧ src = .i32)
section Runs
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm
def observedReport (kind : Kind) (ty src : Clif.Ty) (signed : Bool) : Option Bool :=
  (Stock.lower (function kind ty src signed)).toOption.map (fun result =>
    decide (aliasNum result.final.alias 192 = 192 ∧ aliasNum result.final.alias 193 = 193) && result.blockScans.toList.any (fun event =>
      decide (ctxKey event.ctx = ctxKey (built kind ty src signed).1) && event.output.records.any (fun record =>
        record.inst == 1 && decide (record.output.state.demand = demand) && record.input.base.nextVreg == 196 &&
        record.output.step.any (fun step => step.decision == .emitted &&
          decide (step.rules.getLast? = some kind.rule.id ∧ step.results = [[.vreg 196 .int]])))))
end Runs

end Backend.Stock.Proof.ScalarAddSub.ExtensionWitness
