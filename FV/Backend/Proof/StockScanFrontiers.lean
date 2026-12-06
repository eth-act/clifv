import FV.Backend.Proof.StockAllocationFlow

/-! Every recorded scan input retains the block's initial allocation frontier. -/
namespace Backend.Stock.Proof

/-- The real backward scan carries the initial fresh frontier to every recorded
instruction input, rather than only to the final block state. -/
theorem stock_scanBlock_frontiers {ctx : Ctx} {block ti : Nat} {branch : Bool}
    {indices : List Nat} {st : State} {output : BlockScan} {cap : Nat}
    (bound : cap ≤ st.base.nextVreg)
    (h : scanBlock ctx block ti branch indices st = .ok output) :
    ∀ r ∈ output.records, cap ≤ r.input.base.nextVreg := by
  have cert := runScans_spec h
  clear h
  induction cert with
  | nil st => simp
  | cons head rest ih =>
    intro record mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact bound
    · exact ih (Nat.le_trans bound (stock_scan_allocationLe head).1) record mem

end Backend.Stock.Proof
