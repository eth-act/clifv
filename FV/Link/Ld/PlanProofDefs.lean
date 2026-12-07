import FV.Link.Ld.Plan

/-! # The linker's plan: the definitions the executables run

`tlsBase`, `Plan.regionInB`, and `chainB_pairwise` (the `@[csimp]` equations of
`FV/Link/Ld/DataFast.lean` are proved with it). The other theorems are in
`FV/Link/Ld/PlanProof.lean`.
-/

namespace Link.Ld

theorem chainB_pairwise {α : Type} {r : α → α → Bool}
    (htr : ∀ a b c, r a b = true → r b c = true → r a c = true) :
    ∀ {l : List α}, chainB r l = true → l.Pairwise (fun a b => r a b = true)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [chainB, Bool.and_eq_true] at h
    have ih := chainB_pairwise htr (l := b :: rest) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact htr _ _ _ h.1 (List.rel_of_pairwise_cons ih hc)

/-- The thread-pointer offset of the start of a TLS block aligned to `al` (AArch64: after the
16-byte TCB). -/
def tlsBase (al : Nat) : Nat := (16 + max al 1 - 1) / max al 1 * max al 1

/-- **The region `[R, R + n)` lies in the `R E` segment's file bytes** (after the headers). -/
def Plan.regionInB (pl : Plan) (R n : Nat) : Bool :=
  pl.segs.any fun s => s.kind == 1 && decide (s.vaddr ≤ R) && decide (R < s.vaddr + s.memsz) &&
    decide (R + n ≤ s.vaddr + s.filesz) && decide (pl.hdrEnd ≤ s.offset + (R - s.vaddr))

end Link.Ld
