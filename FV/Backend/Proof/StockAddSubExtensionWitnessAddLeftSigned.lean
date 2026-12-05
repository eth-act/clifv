import FV.Backend.Proof.StockAddSubExtensionWitnessData

namespace Backend.Stock.Proof.ScalarAddSub.ExtensionWitness
open Backend.Proof Backend.Proof.Driver Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

attribute [local irreducible] Isle.Aarch64.program Stock.runTerm
attribute [local semireducible] Isle.Aarch64.program Stock.runTerm

private theorem observed_addLeft_true_16_8 : observedReport .addLeft .i16 .i8 true = some true := by decide +kernel
private theorem observed_addLeft_true_32_8 : observedReport .addLeft .i32 .i8 true = some true := by decide +kernel
private theorem observed_addLeft_true_32_16 : observedReport .addLeft .i32 .i16 true = some true := by decide +kernel
private theorem observed_addLeft_true_64_8 : observedReport .addLeft .i64 .i8 true = some true := by decide +kernel
private theorem observed_addLeft_true_64_16 : observedReport .addLeft .i64 .i16 true = some true := by decide +kernel
private theorem observed_addLeft_true_64_32 : observedReport .addLeft .i64 .i32 true = some true := by decide +kernel

theorem observedAddLeftSigned (ty src : Clif.Ty) (supported : Supported ty src) :
    observedReport .addLeft ty src true = some true := by
  rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact observed_addLeft_true_16_8
  · exact observed_addLeft_true_32_8
  · exact observed_addLeft_true_32_16
  · exact observed_addLeft_true_64_8
  · exact observed_addLeft_true_64_16
  · exact observed_addLeft_true_64_32

end Backend.Stock.Proof.ScalarAddSub.ExtensionWitness
