import FV.Clif.Syntax

namespace Opt.Proof

/-- A type strictly narrower than a scalar immediate type is also a scalar immediate type. -/
theorem narrow_scalar {n w : Clif.Ty} (h : n.width < w.width)
    (hw : w ≠ .i128) (hv : w.isVec = false) : n ≠ .i128 ∧ n.isVec = false := by
  cases w <;> cases n <;> simp_all [Clif.Ty.width]

end Opt.Proof
