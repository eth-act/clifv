import FV.Backend.Lowering.StockVoidCallNI
import FV.E2E.PreparedReturnPinPipelineDefs
import FV.E2E.ReturnPinCheckIdx
import FV.E2E.SemanticPipelineCheckWith

/-! # The ABI-aware checks with void calls: the definitions the executables run

`returnPinCallsExtra`, `okRReturnPinCalls`, its std-sized form `okRReturnPinCallsFast` and the
`@[csimp]` equation `okRReturnPinCalls_eq_fast`, kept with the definitions so that every importer
compiles `okRReturnPinCalls` to the fast form. The theorems are in
`FV/E2E/PreparedReturnPinCalls.lean`.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver
set_option autoImplicit false

/-- Extend only source-class admission. The existing global and per-function checks remain. -/
def returnPinCallsExtra (f : Clif.Function) (vc : VCode) : Bool :=
  Stock.MemorySretCopy.check f vc || Stock.VoidCall.NI.check f vc

def okRReturnPinCalls (stage : Clif.Function → VCode → VCode) (I : LinkInput) (R : Res) : Bool :=
  okRSemanticFor returnPinCallsExtra stage I R && (progOf R).funcs.all (returnPinChecks I R)

/-- Reuse the proved physical return cache once for the complete program, with each function's
call sites tested against the entries they may enter (`returnPinsIdx_eq`, #1108) and the functions
in parallel tasks (`Link.parMap`). -/
def okRReturnPinCallsFast (stage : Clif.Function → VCode → VCode) (I : LinkInput) (R : Res) : Bool :=
  okRSemanticFor returnPinCallsExtra stage I R &&
    let C := ReturnPinCtx.of I R
    let Y := ReturnPinIdx.of C
    (Link.parMap (returnPinsIdx C Y) (progOf R).funcs).all id

@[csimp] theorem okRReturnPinCalls_eq_fast : @okRReturnPinCalls = @okRReturnPinCallsFast := by
  funext stage I R
  unfold okRReturnPinCalls okRReturnPinCallsFast
  dsimp only
  rw [Link.parMap_eq, List.all_map]
  simp only [Function.comp_def, id_eq, returnPinsIdx_eq]
  rw [show returnPinsWith (ReturnPinCtx.of I R) = returnPinChecks I R from
    funext (returnPinsWith_of I R)]

end E2E.LinkCheck
