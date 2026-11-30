import FV.Backend.Proof.IselMemArm
import FV.Backend.Proof.IselMemSem
import FV.E2E.Statement
import FV.E2E.HalfwordPlan

namespace E2E.HalfwordPlan
open Backend.Proof

/-- A successful source halfword load observes the same two bytes as Arm, under
    the ordinary live-memory relation. -/
theorem read_eq {F : BitVec 64 → Prop} {syms : String → Option Nat}
    {cm : Clif.Mem} {s : Arm.ArmState} (mem : MemRel F syms cm s)
    {a : BitVec 64} {v : BitVec 16} (loaded : cm.load {} a.toNat 2 16 = .ok v) :
    Arm.read_mem_bytes 2 a s = v := by
  unfold Clif.Mem.load at loaded
  obtain ⟨_, hvalid, loaded⟩ := res_bind_eq_ok loaded
  have valid := checkAccess_ok hvalid
  have bits : cm.readBits false a.toNat 2 16 = some v := by
    change Clif.Res.ofOption _ (cm.readBits false a.toNat 2 16) = .ok v at loaded
    cases h : cm.readBits false a.toNat 2 16 <;> simp_all
  have agreement := readBits_getLsbD_eq (s := s) bits (mem.valid _ _ valid).1
    (fun _ hi b hb => mem.bytes _ b (valid_sub valid hi) hb)
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h := (agreement i).symm
  simpa using h

end E2E.HalfwordPlan
