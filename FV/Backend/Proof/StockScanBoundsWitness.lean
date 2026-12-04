import FV.Backend.Proof.StockScanBounds

namespace Backend.Stock.Proof

open Backend.Proof Isle Isle.Interp Isle.Aarch64
attribute [local irreducible] Isle.Aarch64.program
set_option maxRecDepth 4096

private def opportunityCtx : Ctx :=
  { sinkCtx with insts := #[⟨.op .unit, [0], [.int 8], some (.iconst .i8 9)⟩] }
private def opportunity : State :=
  { sinkState with
    demand := #[1, 0]
    entryColor := #[0]
    alias := #[some 0]
    opportunistic := #[some ⟨0, [.vreg 197 .int], 1⟩, none] }
private def committed : State :=
  { scanState opportunity 0 with
    alias := (opportunity.alias ++ Array.replicate 192 none).set! 192 (some 197),
    opportunistic := #[none, none] }
private def committedScan : Scan :=
  ⟨committed, some ⟨0, 0, .opportunistic, scanState opportunity 0, committed, [], [], #[]⟩, #[]⟩
private theorem maps :
    ∀ x r, opportunityCtx.valueReg? x = some r → ∃ n, r = .vreg n .int ∧ n < 194 := by
  intro x r h
  cases x with
  | zero => cases h; exact ⟨192, rfl, by decide⟩
  | succ x =>
    cases x with
    | zero => cases h; exact ⟨193, rfl, by decide⟩
    | succ x => simp [opportunityCtx, sinkCtx, Ctx.valueReg?] at h
private theorem payloads :
    ∀ r ∈ opportunityCtx.tryRegs.2, ∃ n, r = .vreg n .int ∧ n < 194 := by
  simp [opportunityCtx, sinkCtx]

set_option maxHeartbeats 2000000 in
/-- An actual opportunistic scan grows the alias array below the cap while
pointing at a temporary above it; the cap bounds destinations, not targets. -/
theorem stock_scan_aliasBelow_witness :
    scanInstruction opportunityCtx 0 0 1 false opportunity = .ok committedScan ∧
      committedScan.state.alias[192]? = some (some 197) ∧
      committedScan.state.alias.size = 193 ∧ committedScan.state.alias.size ≤ 194 := by
  have run : scanInstruction opportunityCtx 0 0 1 false opportunity = .ok committedScan := rfl
  exact ⟨run, rfl, rfl, stock_scan_aliasBelow payloads maps (by decide) run⟩

private def committedBlock : BlockScan := ⟨committed, [⟨0, opportunity, committedScan⟩], #[]⟩

set_option maxHeartbeats 2000000 in
theorem stock_scanBlock_aliasBelow_witness :
    scanBlock opportunityCtx 0 1 false [0] opportunity = .ok committedBlock ∧
      committedBlock.state.alias[192]? = some (some 197) ∧
      committedBlock.state.alias.size ≤ 194 := by
  have run : scanBlock opportunityCtx 0 1 false [0] opportunity = .ok committedBlock := rfl
  exact ⟨run, rfl, stock_scanBlock_aliasBelow payloads maps (by decide) run⟩

end Backend.Stock.Proof
