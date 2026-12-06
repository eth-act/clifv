import FV.Backend.Proof.StockMinMaxNarrowConstantDriverRunsData

namespace Backend.Stock.Proof.ScalarSelect

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
section Kernel
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm
private theorem observed_false_false_true (unsigned maximum : Bool) :
    narrowConstantObserved unsigned maximum false false true := by
  unfold narrowConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
private theorem observed_true_false_true (unsigned maximum : Bool) :
    narrowConstantObserved unsigned maximum true false true := by
  unfold narrowConstantObserved
  cases unsigned <;> cases maximum <;> decide +kernel
end Kernel

theorem narrowConstantObservedLargeRight (unsigned maximum half : Bool) :
    narrowConstantObserved unsigned maximum half false true := by
  cases half
  · exact observed_false_false_true unsigned maximum
  · exact observed_true_false_true unsigned maximum

end Backend.Stock.Proof.ScalarSelect
