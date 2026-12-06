import FV.Backend.Proof.StockMinMaxWideConstantDriverRunsData

namespace Backend.Stock.Proof.ScalarSelect

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
section Kernel
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm
private theorem observed_false_false_false (unsigned maximum : Bool) :
    wideConstantObserved unsigned maximum false false false := by
  unfold wideConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
private theorem observed_true_false_false (unsigned maximum : Bool) :
    wideConstantObserved unsigned maximum true false false := by
  unfold wideConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
end Kernel

theorem wideConstantObservedSmallRight (unsigned maximum wide : Bool) :
    wideConstantObserved unsigned maximum wide false false := by
  cases wide
  · exact observed_false_false_false unsigned maximum
  · exact observed_true_false_false unsigned maximum

end Backend.Stock.Proof.ScalarSelect
