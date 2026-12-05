import FV.Backend.Proof.StockMinMaxRegisterDriverRuns
import FV.Backend.Proof.StockMinMaxNarrowFixtures
namespace Backend.Stock.Proof.ScalarSelect
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
open MinMaxRegisterFixture
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
def narrowConstantObserved (unsigned maximum half left large : Bool) : Prop :=
    (Stock.lower (narrowConstantFunction unsigned maximum half left large)).toOption.map (fun result =>
      decide (aliasNum result.final.alias 192 = 192) &&
      decide (aliasNum result.final.alias 193 = narrowConstantTarget half large) &&
      result.blockScans.toList.any (fun event =>
        decide (minmaxCtxKey event.ctx = minmaxCtxKey (narrowConstantBuilt unsigned maximum half left large).1) &&
        event.output.records.any (fun record => record.inst == (1 : Nat) &&
          record.output.step.any (fun step => step.decision == .emitted &&
            decide (step.rules.getLast? = some (minmaxRule unsigned maximum).id))))) = some true
end Backend.Stock.Proof.ScalarSelect
