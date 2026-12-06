import FV.Backend.Proof.StockMinMaxNarrowConstantDriverRunsData

namespace Backend.Stock.Proof.ScalarSelect

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
section Kernel
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm
private theorem observed_false_true_false (unsigned maximum : Bool) :
    narrowConstantObserved unsigned maximum false true false := by
  unfold narrowConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
private theorem observed_true_true_false (unsigned maximum : Bool) :
    narrowConstantObserved unsigned maximum true true false := by
  unfold narrowConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
end Kernel

theorem narrowConstantObservedSmallLeft (unsigned maximum half : Bool) :
    narrowConstantObserved unsigned maximum half true false := by
  cases half
  · exact observed_false_true_false unsigned maximum
  · exact observed_true_true_false unsigned maximum

end Backend.Stock.Proof.ScalarSelect
