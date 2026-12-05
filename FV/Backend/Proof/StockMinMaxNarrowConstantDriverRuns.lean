import FV.Backend.Proof.StockMinMaxNarrowConstantDriverRunsSmallLeft
import FV.Backend.Proof.StockMinMaxNarrowConstantDriverRunsSmallRight
import FV.Backend.Proof.StockMinMaxNarrowConstantDriverRunsLargeLeft
import FV.Backend.Proof.StockMinMaxNarrowConstantDriverRunsLargeRight

namespace Backend.Stock.Proof.ScalarSelect

/-- Every signed/unsigned min/max operation, width, operand direction and
constant encoding class has an actual retained driver run and checked aliases. -/
theorem stock_minmax_narrow_constant_driver_observed (unsigned maximum half left large : Bool) :
    narrowConstantObserved unsigned maximum half left large := by
  cases left <;> cases large
  · exact narrowConstantObservedSmallRight unsigned maximum half
  · exact narrowConstantObservedLargeRight unsigned maximum half
  · exact narrowConstantObservedSmallLeft unsigned maximum half
  · exact narrowConstantObservedLargeLeft unsigned maximum half

end Backend.Stock.Proof.ScalarSelect
