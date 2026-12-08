import FV.Backend.Proof.DefGenDom
import FV.Backend.Proof.KernelTab

/-!
# Definedness of the ISLE runs: the constructor-tree terms are internal

The kernel-checked certificate of `FV/Backend/Proof/DefGenWrap.lean`, over the exported program and
`wrapper` (`DefGenDom`) only, so that an edit of the instruction selector or of its proofs does not
re-check it.
-/

namespace Backend.Proof.DefGen

open Backend Isle Isle.Aarch64

set_option maxRecDepth 100000

/-- The constructor-tree terms of the program are internal and not multi. -/
def wrapperInternalB (t : TermId) : Bool :=
  (wrapper program t).isNone ||
    match program.term? t with
    | some term => match term.kind with
      | .decl flags (some .internal) _ => !flags.isMulti
      | _ => false
    | none => true

set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
theorem wrapper_internal_ok :
    (List.range program.ruleLists.size).all wrapperInternalB = true := by
  conv =>
    lhs
    arg 1
    cbv
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

end Backend.Proof.DefGen
