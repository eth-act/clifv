import FV.Backend.Proof.IselMemSem

namespace Backend.Proof

/-- A vector load's full-width register value retains all bits of the CLIF payload. -/
theorem load_q_holds {ty : Clif.Ty}
    {raw : BitVec (8 * 16)} {r : CV} (h : ∀ i, raw.getLsbD i = r.getLsbD i) :
    VHolds ⟨ty, raw.zeroExtend ty.width⟩ r := by
  simp only [VHolds, BitVec.zeroExtend_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_setWidth, h]

/-- An allocated Q register holding a CLIF vector supplies exactly the payload of a 16-byte store. -/
theorem store_q_payload {ty : Clif.Ty} (hw : ty.width = 128) {bits : BitVec ty.width} {r : CV}
    (h : VHolds ⟨ty, bits⟩ r) : bits.cast hw = r := by
  change r.setWidth ty.width = bits at h
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_setWidth]
  simp [hw, hi]

end Backend.Proof
