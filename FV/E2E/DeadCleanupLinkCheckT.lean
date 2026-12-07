import FV.E2E.DeadCleanupLinkCheckTDefs
import FV.E2E.DeadCleanupLinkCheck
import FV.Link.Image
import FV.E2E.PipelineCheckT
import FV.E2E.LinkArmT
import FV.E2E.LinkCheckT
import FV.E2E.LinkCheckFast
import FV.E2E.CalleeWith
import FV.E2E.LinkIdxT

/-! # Typed copies of `FV.E2E.DeadCleanupLinkCheck` (S11e5 Stage C, slice 8)

The declarations of `FV.E2E.DeadCleanupLinkCheck` that depend on the integer link contract
(`LinkSys.Ok`, `LinkSys.Thm`, `okB`, `ArmRefines`), for the typed contract `LinkSys.OkT`
(suffix `T`; `LinkSys.Ok.*` as `LinkSys.OkT.*`). -/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver

theorem okBCleanupTFast_eq (I : LinkInput) : okBCleanupTFast I = okBCleanupT I := by
  simp only [okBCleanupTFast, okBCleanupT, okRWithT, chksWithT, assocMap_fun, globalChksWith_of,
    linkChksWithTI_of, linkChksWithT_of, calleeIntChk, calleeWithB_eq, Link.parMap_eq, List.all_map,
    Function.comp_def, id, LinkInput.resultsCleanup]

theorem okBCleanup_globalT {I : LinkInput} (h : okBCleanupT I = true)
    (c : String × Bool) (hc : c ∈ globalChks I (progOf I.resultsCleanup) (tabOf I.resultsCleanup)) :
    c.2 = true := okRWith_globalT cleanupStage h c hc

theorem okBCleanup_namesT {I : LinkInput} (h : okBCleanupT I = true) :
    ((progOf I.resultsCleanup).funcs.map (·.name)).Nodup := okRWith_namesT cleanupStage h

theorem factsCleanupT {I : LinkInput} (h : okBCleanupT I = true) {g : Clif.Function}
    (hg : g ∈ (progOf I.resultsCleanup).funcs) :
    FactsWithT cleanupStage I I.resultsCleanup g (artOf I.resultsCleanup g) :=
  factsRWithT cleanupStage (resultsCleanup_ok I) h hg

/-- The cleanup checker proves the same linked system contract, with no additional
base-environment, ABI, source or observable-state premise. -/
theorem okBCleanup_soundT {I : LinkInput} (hI : okBCleanupT I = true) {B : BaseEnv}
    {F : BitVec 64 → Prop} (hB : BaseOk (LinkSys.ofInputCleanup I B F))
    (hF : ∀ a, (LinkSys.ofInputCleanup I B F).Img a → F a) :
    (LinkSys.ofInputCleanup I B F).OkT :=
  okRWith_soundT cleanupStage (.inr rfl) (resultsCleanup_ok I) hI hB hF
end E2E.LinkCheck
