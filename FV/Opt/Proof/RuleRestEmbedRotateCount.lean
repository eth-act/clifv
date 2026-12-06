import FV.Opt.Proof.RuleRestEmbedBase

namespace Opt.Proof
open Isle Isle.Opt Clif

/-- Unsigned widening to 64 bits preserves the rotation count. -/
theorem shiftAmt_setWidth64 {v : Nat} (hv : v ≤ 64) (w : Nat) (c : BitVec v) :
    Sem.shiftAmt w (c.setWidth 64) = Sem.shiftAmt w c := by
  rw [Sem.shiftAmt, Sem.shiftAmt, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) hv))]

/-- Rust's signed immediate round trip preserves the unsigned 64-bit count. -/
theorem asU64_imm64OfBits_setWidth {v : Nat} (hv : v ≤ 64) (c : BitVec v) :
    Rust.asU64 (imm64OfBits c) = (c.setWidth 64).toNat := by
  rw [asU64_eq, imm64OfBits_eq hv, BitVec.ofInt_toInt]

example : Sem.shiftAmt 8 ((9#8).setWidth 64) = Sem.shiftAmt 8 (9#8) :=
  shiftAmt_setWidth64 (by decide) 8 (9#8)

example : Rust.asU64 (imm64OfBits (255#8)) = 255 :=
  asU64_imm64OfBits_setWidth (by decide) (255#8)

end Opt.Proof
