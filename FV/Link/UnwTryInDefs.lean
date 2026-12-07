import FV.Clif.Syntax

/-! # The `try_call` table condition: the definitions the executables run

`itemOkB` and `tryTablesB`. The theorems are in `FV/Link/UnwTryIn.lean`. Kept free of proofs.
-/

namespace Link.EhCheck.Complete

set_option autoImplicit false

/-- An exception-table item `lowerFunction`'s unwinding covers: a cleanup (`tag 0`) or catch
(`tag 1`) handler. -/
def itemOkB : Clif.ExnItem → Bool
  | .tag n _ => decide (n ≤ 1)
  | _ => false

/-- **The `try_call` tables of `f`**: each has at least one item, each a `tag 0`/`tag 1`
handler. -/
def tryTablesB (f : Clif.Function) : Bool :=
  f.blocks.all fun B => match B.term with
    | .tryCall _ _ et | .tryCallIndirect _ _ et => !et.items.isEmpty && et.items.all itemOkB
    | _ => true

end Link.EhCheck.Complete
