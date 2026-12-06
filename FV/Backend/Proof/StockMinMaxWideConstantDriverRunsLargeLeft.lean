import FV.Backend.Proof.StockMinMaxWideConstantDriverRunsData

namespace Backend.Stock.Proof.ScalarSelect

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
section Kernel
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm
private theorem observed_false_true_true (unsigned maximum : Bool) :
    wideConstantObserved unsigned maximum false true true := by
  unfold wideConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
private theorem observed_true_true_true (unsigned maximum : Bool) :
    wideConstantObserved unsigned maximum true true true := by
  unfold wideConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
end Kernel

theorem wideConstantObservedLargeLeft (unsigned maximum wide : Bool) :
    wideConstantObserved unsigned maximum wide true true := by
  cases wide
  · exact observed_false_true_true unsigned maximum
  · exact observed_true_true_true unsigned maximum

end Backend.Stock.Proof.ScalarSelect
