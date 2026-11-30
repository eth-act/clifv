import FV.E2E.I128AmodesSource
import FV.E2E.I128AmodesMachine

namespace E2E.I128Amodes

open Backend Backend.Proof

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  address : source.addr = machine.addr

/-- Verify the effective address, its ABI inputs, and load-to-store dataflow of the
actual artifact, including both trap entries. Neither allocation nor lowering is trusted. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : source.addr = machine.addr then some ⟨source, machine, h⟩ else none

private theorem load_word {F : BitVec 64 → Prop} {syms} {m : Clif.Mem} {u : Arm.ArmState}
    (hm : MemRel F syms m u) {a : BitVec 64} {x : BitVec 128} (h : m.load flags a.toNat 16 128 = .ok x) :
    Arm.read_mem_bytes 16 a u = x := by
  unfold Clif.Mem.load at h
  obtain ⟨_, hv, hr⟩ := res_bind_eq_ok h
  have hh := checkAccess_ok hv
  change Clif.Res.ofOption _ (m.readBits false a.toNat 16 128) = .ok x at hr
  have ha : BitVec.ofNat 64 a.toNat = a := (BitVec.ofNat_toNat 64 a).trans (BitVec.setWidth_eq a)
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [← ha]
  symm
  exact readBits_getLsbD_eq (res_ofOption_ok hr) (hm.valid a.toNat 16 hh).1
    (fun i hi b hb => hm.bytes _ b (valid_sub hh hi) hb) j

private theorem store_word {F : BitVec 64 → Prop} {syms} {m m' : Clif.Mem} {s : Arm.ArmState}
    (hm : MemRel F syms m s) {addr : BitVec 64} {x : BitVec 128} (h : m.store flags addr.toNat 16 x = .ok m') :
    MemRel F syms m' (Arm.write_mem_bytes 16 addr x s) := by
  unfold Clif.Mem.store at h
  obtain ⟨_, hv, h⟩ := res_bind_eq_ok h
  obtain ⟨_, _, h⟩ := res_bind_eq_ok h
  have hh := (hm.valid addr.toNat 16 (checkAccess_ok hv)).1
  change Clif.Res.ok (m.writeBits false addr.toNat 16 x) = .ok m' at h
  cases h
  refine ⟨fun a b ha hb => ?_, hm.valid, hm.symbols⟩
  have h64 := (hm.valid a 1 ha).1
  have hc : BitVec.ofNat 64 addr.toNat = addr := (BitVec.ofNat_toNat 64 addr).trans (BitVec.setWidth_eq addr)
  rw [← hc, read_mem_write_mem_bytes x s hh (by omega)]
  rw [Backend.Proof.writeBits_bytes] at hb
  split at hb <;> rename_i hk
  · rw [ite_eq_left hk]; exact Option.some.inj hb
  · rw [ite_eq_right hk]; exact hm.bytes a b ha hb

/-- The normal `MemRel` premises supply valid non-wrapping source allocations and
matching initialized bytes. For heap OOB, the concrete process map must deny a read
of some byte in that very same 16-byte footprint; a trap annotation alone is not a fault. -/
theorem backend_correct_i128_amodes {f : Clif.Function} {fa : FnAsm} (q : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    {F : BitVec 64 → Prop} {syms : String → Option Nat} {mp : ArmFault.MemMap}
    (ent : AbiEntry q.machine.bin base ra s) (entry : ClifEntry f (q.source.addr.profile.args s) cs)
    (memory : MemRel F syms cs.mem s)
    (unmapped : cs.mem.valid (q.source.addr.eval s).toNat 16 = false →
      ∃ k < 16, (mp (q.source.addr.eval s + BitVec.ofNat 64 k)).allows .R = false)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    match Clif.runLoop env p (fuel + q.source.setup.code.length) cs with
    | .returned vs cm => ∃ n, let final := runX (ArmStepX X H fa) n s
      ArmRet ra s final ∧ vs = [⟨.i128, xreg 1 final ++ xreg 0 final⟩] ∧ MemAgree cm final
    | .trapped c => ∃ n, TrapAtF mp q.machine.bin base c (runX (ArmStepX X H fa) n s)
    | .stuck _ | .outOfFuel => True := by
  have src := q.source.run entry env p fuel
  cases h : Clif.runLoop env p (fuel + q.source.setup.code.length) cs with
  | stuck _ | outOfFuel => trivial
  | trapped c =>
    rw [h] at src
    obtain ⟨rfl, bad⟩ := src
    exact ⟨_, q.machine.fault ent (q.address ▸ unmapped bad)⟩
  | returned vs cm =>
    rw [h] at src
    obtain ⟨bits, load, ⟨post, store, rfl⟩, rfl⟩ := src
    obtain ⟨ret, vals, mem⟩ := q.machine.run (X := X) (H := H) ent
    rw [← q.address, load_word memory load] at vals mem
    refine ⟨_, ret, ?_, ?_⟩
    · rw [vals]
    · intro a b ha hb
      simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at ha hb
      simpa only [Arm.read_mem, Arm.read_store, mem] using (store_word memory store).bytes a b ha hb

end E2E.I128Amodes
