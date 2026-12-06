import FV.Backend.Proof.StockShiftWitnessInputsData

namespace Backend.Stock.Proof.ScalarShift.Witness
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
section Runs
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm

private theorem observed_lsr_i8_false : observedReport .lsr .i8 false = some true := by decide +kernel
private theorem observed_lsr_i16_false : observedReport .lsr .i16 false = some true := by decide +kernel
private theorem observed_lsr_i32_false : observedReport .lsr .i32 false = some true := by decide +kernel
private theorem observed_lsr_i64_false : observedReport .lsr .i64 false = some true := by decide +kernel

theorem observedLsrRegister (ty : Clif.Ty)
    (supported : ty = .i8 ∨ ty = .i16 ∨ ty = .i32 ∨ ty = .i64) :
    observedReport .lsr ty false = some true := by
  rcases supported with rfl | rfl | rfl | rfl
  · exact observed_lsr_i8_false
  · exact observed_lsr_i16_false
  · exact observed_lsr_i32_false
  · exact observed_lsr_i64_false

end Runs
end Backend.Stock.Proof.ScalarShift.Witness
