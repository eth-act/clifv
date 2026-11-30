import FV.E2E.I128StackTrapSource
import FV.E2E.I128StackTrapMachine

namespace E2E.I128StackTrap
open Backend Backend.Proof I128Stack
set_option autoImplicit false

structure Checked (f : Clif.Function) (size : Nat) (fa : FnAsm) where
  source : Source f
  machine : Machine size source.offset fa

/-- The actual code must use the effective address computed from the declared slot layout and
source displacement, and must carry both stock trap annotations. -/
def check (f : Clif.Function) (size : Nat) (fa : FnAsm) : Option (Checked f size fa) := do
  let source ← checkSource f
  let machine ← checkMachine size source.offset fa
  pure ⟨source,machine⟩

private theorem afterPrologue {F : BitVec 64 → Prop} {syms : String → Option Nat} {m : Clif.Mem}
    {s u : Arm.ArmState} (hm : MemRel F syms m s) (h : ∀ a, ¬F a → u.mem a = s.mem a) : MemRel F syms m u := by
  refine ⟨fun a b ha hb => ?_,hm.valid,hm.symbols⟩
  have hh := (hm.valid a 1 ha).2 0 (by decide)
  simp only [Nat.add_zero] at hh
  rw [← hm.bytes a b ha hb]
  exact h _ hh

private theorem writePairRel {F : BitVec 64 → Prop} {syms : String → Option Nat} {m m' : Clif.Mem} {u : Arm.ArmState}
    {A : Nat} {x : BitVec 128} (hm : MemRel F syms m u) (h : m.store flags A 16 x = .ok m') :
    MemRel F syms m' (Arm.write_mem_bytes 16 (BitVec.ofNat 64 A) x u) := by
  unfold Clif.Mem.store at h
  obtain ⟨_,hv,h⟩ := res_bind_eq_ok h
  obtain ⟨_,_,h⟩ := res_bind_eq_ok h
  have hh := (hm.valid A 16 (checkAccess_ok hv)).1
  change Clif.Res.ok (m.writeBits false A 16 x) = .ok m' at h
  cases h
  refine ⟨fun a b ha hb => ?_,hm.valid,hm.symbols⟩
  have h64 := (hm.valid a 1 ha).1
  rw [read_mem_write_mem_bytes x u hh (by omega)]
  rw [Backend.Proof.writeBits_bytes] at hb
  split at hb <;> rename_i hk
  · rw [ite_eq_left hk]; exact Option.some.inj hb
  · rw [ite_eq_right hk]; exact hm.bytes a b ha hb

/-- For a valid, writable access inside the explicit stack slot, both the CLIF and the
checked stock instructions return `i8 1`, with the usual ABI and live-memory guarantees.
The trap-table check does not assert refinement of invalid or read-only accesses. -/
theorem backend_correct_i128_stack_trap {f : Clif.Function} {fa : FnAsm} {size : Nat} (q : Checked f size fa)
    {X : ExtSem} {H : ArmHooks} {env : Clif.Env} {p : Clif.Program} {base ra : BitVec 64}
    {s : Arm.ArmState} {cs : Clif.State} {syms : String → Option Nat}
    (abi : AbiEntry q.machine.bin base ra s) (room : size+16 ≤ (spOf s).toNat)
    (entry : ClifEntry f [⟨.i128,word s⟩] cs)
    (slots : SlotRel f (spOf s - 16#64 - BitVec.ofNat 64 size).toNat cs.frame.slots)
    (mem : MemRel (ProbeOff.FrameRecord s) syms cs.mem s)
    (valid : cs.mem.valid (concreteAddr s size q.source.offset).toNat 16 = true)
    (writable : cs.mem.readonlyAt (concreteAddr s size q.source.offset).toNat 16 = false)
    (fuel : Nat) :
    ∃ n cm, let final := runX (ArmStepX X H fa) n s
      Clif.runLoop env p (fuel+5) cs = .returned [⟨.i8,(xreg 0 final).setWidth 8⟩] cm ∧
      ArmRet ra s final ∧ MemAgree cm final := by
  let A := (concreteAddr s size q.source.offset).toNat
  have ha : A = (spOf s).toNat-16-size+q.source.offset := concreteAddr_toNat room q.machine.below
  have place (b : Nat) (hb : cs.frame.slots.lookup q.source.shape.slot = some b) :
      b + q.source.shape.offset = A := by
    obtain ⟨off,ho,e⟩ := slots q.source.shape.slot b hb
    rw [q.source.slotLayout] at ho
    cases ho
    rw [e, ProbeOff.bodySp_toNat room, ha]
    simp only [Source.offset,Nat.add_assoc]
  obtain ⟨m',hst,source⟩ := q.source.run (env := env) (p := p) entry place (BitVec.isLt _) valid writable fuel
  obtain ⟨n,hret,result,u,hsp,hword,hbefore,hmem⟩ := q.machine.run (X := X) (H := H) abi room
  have baseRel := afterPrologue mem hbefore
  have haddr : addr u q.source.offset = BitVec.ofNat 64 A := by
    change spOf u + BitVec.ofNat 64 q.source.offset = _
    rw [hsp]
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have live := writePairRel baseRel hst
  have hm : (runX (ArmStepX X H fa) n s).mem = (Arm.write_mem_bytes 16 (BitVec.ofNat 64 A) (word s) u).mem := by
    rw [hmem,memAfter,writePair,haddr]
    change (Arm.write_mem_bytes 16 _ (word u) _).mem = _
    rw [hword]
  refine ⟨n,(m'.free (cs.frame.slots.map (·.2))).leave,?_,hret,?_⟩
  · rw [result]
    exact source
  · exact memAgree_of (memRel_leave (memRel_free live _)) (fun a _ => congrFun hm a)

end E2E.I128StackTrap
