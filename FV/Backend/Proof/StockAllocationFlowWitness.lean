import FV.Backend.Proof.StockAllocationFlow
import FV.Backend.Proof.StockScanBoundsWitness

namespace Backend.Stock.Proof

open Backend.Proof Backend.Proof.Flow Isle Isle.Interp Isle.Aarch64
attribute [local irreducible] Isle.Aarch64.program
set_option maxRecDepth 4096

/-- A complete opportunistic scan installs an alias without moving the frontier. -/
theorem stock_scan_allocationLe_witness :
    ∃ ctx st output, scanInstruction ctx 0 0 1 false st = .ok output ∧
      AllocationLe st output.state ∧ output.state.alias[192]? = some (some 197) ∧
      output.state.base.nextVreg = 194 := by
  obtain ⟨run, alias, _, _⟩ := stock_scan_aliasBelow_witness
  exact ⟨_, _, _, run, stock_scan_allocationLe run, alias, rfl⟩

/-- A real tail-recursive block scan also retains its allocation frontier. -/
theorem stock_scanBlock_allocationLe_witness :
    ∃ ctx st output, scanBlock ctx 0 1 false [0] st = .ok output ∧
      AllocationLe st output.state ∧ output.state.alias[192]? = some (some 197) ∧
      output.state.base.nextVreg = 194 := by
  obtain ⟨run, alias, _⟩ := stock_scanBlock_aliasBelow_witness
  exact ⟨_, _, _, run, stock_scanBlock_allocationLe run, alias, rfl⟩

end Backend.Stock.Proof
