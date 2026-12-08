import FV.Isle.Generated.Closure

/-!
# The emitter-subset closure roots

`closureRoot`, the rule predicate of `FV/Backend/Proof/IselContract.lean` that the decided call
tables evaluate (`FV/E2E/LinkOwnCallsRunCheck.lean`); `IselContract` imports this module.
-/

namespace Backend.Proof

open Isle Isle.Aarch64

/-- Rule `r` is a root rule of the emitter-subset closure (`Isle.Aarch64.Closure`). -/
def closureRoot (r : Rule) : Bool := Closure.rules.any fun c => c.isRoot && c.rule == r.id

end Backend.Proof
