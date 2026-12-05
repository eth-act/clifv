import FV.Backend.Proof.StockShiftWitnessInputsData

namespace Backend.Stock.Proof.ScalarShift.Witness
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
section Runs
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm

private theorem observed_asr_i8_true : observedReport .asr .i8 true = some true := by decide +kernel
private theorem observed_asr_i16_true : observedReport .asr .i16 true = some true := by decide +kernel
private theorem observed_asr_i32_true : observedReport .asr .i32 true = some true := by decide +kernel
private theorem observed_asr_i64_true : observedReport .asr .i64 true = some true := by decide +kernel

theorem observedAsrLiteral (ty : Clif.Ty)
    (supported : ty = .i8 ∨ ty = .i16 ∨ ty = .i32 ∨ ty = .i64) :
    observedReport .asr ty true = some true := by
  rcases supported with rfl | rfl | rfl | rfl
  · exact observed_asr_i8_true
  · exact observed_asr_i16_true
  · exact observed_asr_i32_true
  · exact observed_asr_i64_true

end Runs
end Backend.Stock.Proof.ScalarShift.Witness
