import FV.Backend.Proof.StockScanFrontiers
import FV.Backend.Proof.StockAllocationFlowWitness

namespace Backend.Stock.Proof

/-- An actual opportunistic block scan has a recorded input and a nontrivial
installed alias, so the per-record frontier guarantee is inhabited. -/
theorem stock_scanBlock_frontiers_witness :
    ∃ ctx st output, scanBlock ctx 0 1 false [0] st = .ok output ∧
      output.state.alias[192]? = some (some 197) ∧ output.records ≠ [] ∧
      (∀ r ∈ output.records, st.base.nextVreg ≤ r.input.base.nextVreg) := by
  obtain ⟨ctx, st, output, run, _, alias, _⟩ := stock_scanBlock_allocationLe_witness
  have nonempty : output.records ≠ [] := by
    have order := (runScans_spec run).order
    intro empty
    rw [empty] at order
    cases order
  exact ⟨ctx, st, output, run, alias, nonempty, stock_scanBlock_frontiers (Nat.le_refl _) run⟩

end Backend.Stock.Proof
