import FV.Backend.Proof.IselContract
import FV.Clif.FSemFma

/-!
# Operation-level correctness of the second-multiplicand `fneg` folds

`fmadd` rule 3 emits `fmsub`; `fnmsub` rule 3 emits `fnmadd`. Each produces a concrete
result permitted by CLIF's `fma`, for both scalar precisions. The exact source input bits and
all uses of the chosen result stay unchanged. These lemmas do not apply to the deterministic
source interpreter or remove the `FmaNegYFree` restriction on its lowering theorem.
-/

namespace Backend.Proof

open Clif.FSem

/-- `fma x (fneg y) z` lowered to `fmsub x y z`. -/
theorem fmsub_negY_permitted (f : IEEE.Fmt) (hf : 0 < f.F) (x y z : IEEE.Bits f) :
    FmaResult f x (IEEE.neg f y) z (fpu3Val .mSub f x y z) :=
  fmaResult_negY f hf x y z

/-- `fma x (fneg y) (fneg z)` lowered to `fnmadd x y z`. -/
theorem fnmadd_negY_permitted (f : IEEE.Fmt) (hf : 0 < f.F) (x y z : IEEE.Bits f) :
    FmaResult f x (IEEE.neg f y) (IEEE.neg f z) (fpu3Val .nMAdd f x y z) :=
  fmaResult_negY f hf x y (IEEE.neg f z)

end Backend.Proof
