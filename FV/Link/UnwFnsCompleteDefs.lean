import FV.Backend.Asm

/-! # No block-label alias to the entry block: the definition the executables run

`aliasEntryOkB`. The theorems are in `FV/Link/UnwFnsComplete.lean`. Kept free of proofs.
-/

namespace Link.EhCheck.Complete

set_option autoImplicit false

open Backend

/-- No block-label alias of the emitted code resolves to the entry block (decidable): a landing
pad `callSites` resolves through an alias (`siteLabs`) is then at a label other than the
entry's, at offset ≥ 8. (Since #553 `callSites` reads `MachBuffer`'s aliases `fa.alias`; an
alias to the entry block would need a forwarding block `b <entry>`. On the pipeline's output
there is none (`alias_ne_entry` with `fwd_ne_entry_input`, FV/Link/UnwTryIn.lean): this check is
the premise of the generic `padsNonzero_complete` only, where `vc` is arbitrary.) -/
def aliasEntryOkB (af : AFunc) (fa : FnAsm) : Bool :=
  fa.alias.all fun p => some p.2 != af.blocks[0]?.map (·.1)

end Link.EhCheck.Complete
