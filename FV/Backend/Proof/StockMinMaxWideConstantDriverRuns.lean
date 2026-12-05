import FV.Backend.Proof.StockMinMaxWideConstantDriverRunsSmallLeft
import FV.Backend.Proof.StockMinMaxWideConstantDriverRunsSmallRight
import FV.Backend.Proof.StockMinMaxWideConstantDriverRunsLargeLeft
import FV.Backend.Proof.StockMinMaxWideConstantDriverRunsLargeRight

namespace Backend.Stock.Proof.ScalarSelect

/-- Every signed/unsigned min/max operation, width, operand direction and
constant encoding class has an actual retained driver run and checked aliases. -/
theorem stock_minmax_wide_constant_driver_observed (unsigned maximum wide left large : Bool) :
    wideConstantObserved unsigned maximum wide left large := by
  cases left <;> cases large
  · exact wideConstantObservedSmallRight unsigned maximum wide
  · exact wideConstantObservedLargeRight unsigned maximum wide
  · exact wideConstantObservedSmallLeft unsigned maximum wide
  · exact wideConstantObservedLargeLeft unsigned maximum wide

end Backend.Stock.Proof.ScalarSelect
