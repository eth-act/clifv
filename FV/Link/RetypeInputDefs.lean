import FV.E2E.SrcScopeDefs
import FV.Link.Layout
import FV.Opt.ConstPhiSelect
import FV.Opt.Retype

/-! # Checked vector retyping of the linked compiler's input: the definitions

`link-check` and `lean-link` run these; the theorems about them are in
`FV/Link/RetypeInput.lean`. Kept free of proofs.
-/

namespace Link

open E2E.LinkCheck Opt.Retype

/-- Preserve the link input's header and metadata. Reject a transformed input if its
printed CLIF does not parse back to the function selected for scalar legalization. -/
def retypeInput (fi : FnInput) : Except String FnInput :=
  let f := fi.src
  if useVec128 f then
    let g := prepareVec128 f
    let gi := { fi with clif := clifHeader fi.clif ++ g.print }
    if gi.src = g then .ok gi
    else .error s!"%{f.name}: retyped CLIF does not parse back to the selected function"
  else .ok fi

/-- Retype the compilation copy, without changing the original bundle or placement metadata. -/
def LinkSpec.retypeVec128 (S : LinkSpec) : Except String LinkSpec := do
  let funcs ← S.funcs.mapM retypeInput
  return { S with funcs }

end Link
