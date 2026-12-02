import FV.E2E.Statement
import FV.E2E.ExecWords
import FV.Backend.Proof.NativeQABI
import FV.E2E.GuardedVecMem
import FV.Backend.Proof.NativeQContext
import FV.Backend.Proof.IselCmpRun
import FV.Backend.Proof.LowerContract
import FV.Backend.Proof.PairsC
import FV.Backend.Proof.IselCtlCallF

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- Stack probes below a non-wrapping frame cannot touch incoming arguments. -/
theorem probeHit_above_entry {af : AFunc} {sp a : BitVec 64}
    (hroom : 16 + 4096 * probeCount (probeTotal af.frameSize af.isCaller) ≤ sp.toNat)
    (ha : sp.toNat ≤ a.toNat) : probeHit af sp a = false := by
  suffices hh : probeHitN (probeCount (probeTotal af.frameSize af.isCaller)) sp a = false by
    simp [probeHit, hh]
  unfold probeHitN probeHitB
  apply List.any_eq_false.mpr
  intro k hk h
  have hk' := List.mem_range.mp hk
  have hsp := sp.isLt
  have h16 : (16#64 : BitVec 64) ≤ sp := by change 16 ≤ sp.toNat; omega
  have hs16 := BitVec.toNat_sub_of_le h16
  change (sp - 16#64).toNat = sp.toNat - 16 at hs16
  have hoff : (BitVec.ofNat 64 (4096 * (k + 1))).toNat = 4096 * (k + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : BitVec.ofNat 64 (4096 * (k + 1)) ≤ sp - 16#64 := by
    change (BitVec.ofNat 64 (4096 * (k + 1))).toNat ≤ (sp - 16#64).toNat
    rw [hoff, hs16]
    omega
  have hp := BitVec.toNat_sub_of_le hle
  rw [hs16, hoff] at hp
  have hle' : sp - 16#64 - BitVec.ofNat 64 (4096 * (k + 1)) ≤ a := by
    change (sp - 16#64 - BitVec.ofNat 64 (4096 * (k + 1))).toNat ≤ a.toNat
    omega
  have hd := BitVec.toNat_sub_of_le hle'
  rw [hp] at hd
  have hlt := of_decide_eq_true h
  omega

/-- Incoming stack argument bytes are unchanged at body entry, including when
the prologue uses inline stack probes. -/
theorem stackArg_bodyBytes {af : AFunc} {entry body : Arm.ArmState} {K : Nat}
    (h : BodyEntry af entry body) (hroom : StackAvail K af entry)
    {off bytes : Nat} (hfit : (spv entry).toNat + off + bytes ≤ 2 ^ 64) :
    Arm.read_mem_bytes bytes (spv entry + BitVec.ofNat 64 off) body =
      Arm.read_mem_bytes bytes (spv entry + BitVec.ofNat 64 off) entry := by
  apply read_mem_bytes_congr
  intro k hk
  rw [h.mem]
  apply probeMem_of_not
  by_cases hf : af.frame = true
  · have hp := probeCount_le af hf
    have hs := hroom.probe.1
    apply probeHit_above_entry (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hok : (BitVec.ofNat 64 (off + k)).toNat = off + k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add_of_lt (by rw [hok]; omega), hok]
    omega
  · simp [probeHit, Bool.eq_false_iff.mpr hf]

/-- The callee's actual frame-relative load reads the complete incoming Q payload. -/
theorem qStackArg_load_entry {af : AFunc} {entry body : Arm.ArmState} {K : Nat}
    (h : BodyEntry af entry body) (hframe : af.frame = true)
    (hroom : StackAvail K af entry)
    (halign : Arm.CheckSPAlignment body) (ctx : FnCtx) (env : Env)
    {v : Clif.Val} {off d : Nat} (hd : d < 32) (hb : v.ty.bytes = 16)
    (harg : StackArgAt v off entry) :
    ∃ loaded, execMInst ctx env (.load .fpuLoad128 (.v d) (.fpOffset (16 + (off : Int))) trustedFlags)
      body = some loaded ∧ VHolds v (regVal loaded (.v d)) := by
  have hfp : regX body (.x 29) = spv entry - 16 := by
    simpa [regX, xreg, rnum, hframe] using h.fp
  have haddr : regX body (.x 29) + BitVec.ofInt 64 (16 + (off : Int)) =
      spv entry + BitVec.ofNat 64 off := by
    rw [BitVec.ofInt_add]
    exact qStackAddr_eq _ _ off hfp
  obtain ⟨pc, tmp, hload⟩ := execMInst_qload_frame ctx env (.x 29) (.inr rfl)
    (.fpOffset (16 + (off : Int))) (16 + (off : Int)) hd trustedFlags body halign rfl
  have hfit := harg.fits
  rw [hb] at hfit
  rw [haddr, stackArg_bodyBytes h hroom hfit] at hload
  refine ⟨_, hload, ?_⟩
  simp only [VHolds, regVal, Arm.write_sfp, Arm.r_of_w_different (by simp : .SFP (rnum d) ≠ .PC),
    Arm.r_of_w_same, BitVec.setWidth_eq]
  have hbytes := harg.bytes
  rw [hb] at hbytes
  exact hbytes

/-- The caller's actual SP-relative Q store establishes the stack-argument relation. -/
theorem qStackArg_store_entry (ctx : FnCtx) (env : Env) (caller : Arm.ArmState)
    (halign : Arm.CheckSPAlignment caller) {v : Clif.Val} {off d : Nat} (hd : d < 32)
    (hb : v.ty.bytes = 16) (hv : VHolds v (regVal caller (.v d)))
    (hfit : (spv caller).toNat + off + 16 ≤ 2 ^ 64)
    (hnc : ∀ k < 16, ¬ CodeAddr caller (spv caller + BitVec.ofNat 64 (off + k))) :
    ∃ stored, execMInst ctx env (.store .fpuStore128 (.v d) (.spOffset off) trustedFlags)
      caller = some stored ∧ StackArgAt v off stored := by
  obtain ⟨pc, tmp, hstore⟩ := execMInst_qstore_frame ctx env .sp (.inl rfl)
    (.spOffset off) off hd trustedFlags caller halign rfl
  let a := spv caller + BitVec.ofNat 64 off
  let payload := Arm.read_sfp 128 (rnum d) caller
  let stored := Arm.w .PC pc (Arm.write_mem_bytes 16 a payload (x16w tmp caller))
  have hs : spv stored = spv caller := by
    change spOf stored = spOf caller
    rw [show spOf stored = Arm.r (.GPR 31#5) stored from rfl]
    simp only [stored, Arm.r_of_w_different (by simp : .GPR 31#5 ≠ .PC),
      Arm.r_of_write_mem_bytes]
    exact (x16w_facts tmp caller).2.2.2.2
  have hp : stored.program = caller.program := by
    simp only [stored, Arm.w_program, Arm.write_mem_bytes_program]
    exact (x16w_facts tmp caller).2.2.1
  refine ⟨stored, hstore, ⟨?_, ?_, ?_⟩⟩
  · rwa [hs, hb]
  · intro k hk
    rw [hs, CodeAddr, hp]
    apply hnc k
    omega
  · rw [hb, hs]
    change (Arm.read_mem_bytes 16 a stored).setWidth v.ty.width = v.bits
    simp only [stored, Arm.read_mem_bytes_of_w,
      Arm.read_mem_bytes_of_write_mem_bytes_same (n := 16) (by decide)]
    simpa [VHolds, payload, Arm.read_sfp, regVal] using hv

/-- Preserving the bytes of one outgoing slot is enough to retain that
argument across writes to other slots. -/
theorem stackArgAt_of_slot_bytes {v : Clif.Val} {off : Nat} {s t : Arm.ArmState}
    (h : StackArgAt v off s) (hsp : spv t = spv s) (hprog : t.program = s.program)
    (hmem : ∀ k < v.ty.bytes,
      t.mem (spv s + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
        s.mem (spv s + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) :
    StackArgAt v off t := by
  constructor
  · simpa [hsp] using h.fits
  · intro k hk
    simpa [hsp, CodeAddr, hprog] using h.noCode k hk
  · rw [hsp, read_mem_bytes_congr (s := t) (t := s) _ _ hmem]
    exact h.bytes

/-- A call transfer that changes only control registers keeps the incoming stack argument. -/
theorem stackArgAt_of_callState {v : Clif.Val} {off : Nat} {s t : Arm.ArmState}
    (h : StackArgAt v off s) (hsp : spv t = spv s) (hmem : t.mem = s.mem)
    (hprog : t.program = s.program) : StackArgAt v off t :=
  stackArgAt_of_slot_bytes h hsp hprog (fun _ _ => by rw [hmem])

/-- Executing a Q outgoing stack store preserves an already prepared
argument at a disjoint slot. Ranges include their last byte. -/
theorem qStackArg_store_keeps_disjoint (ctx : FnCtx) (env : Env)
    {s t : Arm.ArmState} {v : Clif.Val} {off dst d : Nat}
    (halign : Arm.CheckSPAlignment s) (hd : d < 32)
    (harg : StackArgAt v off s) (hwidth : v.ty.bytes ≤ 2 ^ 64)
    (hsep : Arm.mem_separate (spv s + BitVec.ofNat 64 off)
      (spv s + BitVec.ofNat 64 off + BitVec.ofNat 64 (v.ty.bytes - 1))
      (spv s + BitVec.ofNat 64 dst) (spv s + BitVec.ofNat 64 dst + 15#64))
    (hrun : execMInst ctx env (.store .fpuStore128 (.v d) (.spOffset dst) trustedFlags) s = some t) :
    StackArgAt v off t := by
  obtain ⟨pc, tmp, hstore⟩ := execMInst_qstore_frame ctx env .sp (.inl rfl)
    (.spOffset dst) dst hd trustedFlags s halign rfl
  change _ = some (Arm.w .PC pc
    (Arm.write_mem_bytes 16 (spv s + BitVec.ofNat 64 dst)
      (Arm.read_sfp 128 (rnum d) s) (x16w tmp s))) at hstore
  rw [hstore] at hrun
  obtain rfl := Option.some.inj hrun
  have hsp : spv (Arm.w .PC pc
      (Arm.write_mem_bytes 16 (spv s + BitVec.ofNat 64 dst)
        (Arm.read_sfp 128 (rnum d) s) (x16w tmp s))) = spv s := by
    simp only [spv, Arm.r_of_w_different (by simp : .GPR 31#5 ≠ .PC),
      Arm.r_of_write_mem_bytes]
    exact (x16w_facts tmp s).2.2.2.2
  have hprog := (x16w_facts tmp s).2.2.1
  refine ⟨by simpa only [hsp] using harg.fits, ?_, ?_⟩
  · intro k hk
    simpa only [hsp, CodeAddr, Arm.w_program, Arm.write_mem_bytes_program, hprog] using harg.noCode k hk
  · rw [hsp, Arm.read_mem_bytes_of_w,
      Arm.read_mem_bytes_of_write_mem_bytes_different (n2 := 16) hwidth (by decide) hsep]
    cases tmp <;> simpa only [x16w, Arm.read_mem_bytes_of_w] using harg.bytes

/-- Ordered, nonempty stack slots fitting above SP denote disjoint machine
ranges. The upper bound prevents address wrap before the inclusive endpoint. -/
theorem outgoingSlots_mem_separate (sp : BitVec 64) {lo hi n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (horder : lo + n ≤ hi)
    (hfit : sp.toNat + hi + m ≤ 2 ^ 64) :
    Arm.mem_separate (sp + BitVec.ofNat 64 lo)
      (sp + BitVec.ofNat 64 lo + BitVec.ofNat 64 (n - 1))
      (sp + BitVec.ofNat 64 hi)
      (sp + BitVec.ofNat 64 hi + BitVec.ofNat 64 (m - 1)) := by
  have readOffset (i : Nat) (h : sp.toNat + i < 2 ^ 64) :
      (sp + BitVec.ofNat 64 i).toNat = sp.toNat + i := by
    have hmod := Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)
    have hi : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, hmod]
    rw [BitVec.toNat_add_of_lt (by rwa [hi]), hi]
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply Arm.mem_separate_of_lt_or_gt_of_mem_legal_of_mem_legal
  · left
    rw [BitVec.lt_def, readOffset (lo + (n - 1)) (by omega), readOffset hi (by omega)]
    omega
  · simp only [Arm.mem_legal, decide_eq_true_eq, BitVec.le_def]
    rw [readOffset lo (by omega), readOffset (lo + (n - 1)) (by omega)]
    omega
  · simp only [Arm.mem_legal, decide_eq_true_eq, BitVec.le_def]
    rw [readOffset hi (by omega), readOffset (hi + (m - 1)) (by omega)]
    omega

/-- The layout check orders every later outgoing slot after the first one.
A fitting outgoing area therefore supplies physical byte separation. -/
theorem outgoingSlots_head_separate (sp : BitVec 64) {off bytes lo area : Nat}
    {rest : List (Nat × Nat)} (hl : slotsOk ((off, bytes) :: rest) lo area = true)
    (hfit : sp.toNat + area ≤ 2 ^ 64) (hbytes : 0 < bytes)
    {dst width : Nat} (hm : (dst, width) ∈ rest) (hwidth : 0 < width) :
    Arm.mem_separate (sp + BitVec.ofNat 64 off)
      (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 (bytes - 1))
      (sp + BitVec.ofNat 64 dst)
      (sp + BitVec.ofNat 64 dst + BitVec.ofNat 64 (width - 1)) := by
  simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨horder, hend⟩ := slotsOk_bound rest (off + bytes) area hl.2 (dst, width) hm
  exact outgoingSlots_mem_separate sp hbytes hwidth horder (by omega)

/-- Preserve a prepared argument through a suffix of emitted, disjoint
outgoing Q stores. Each edge is an execution of the existing machine form. -/
theorem qStackArg_store_suffix_keeps (ctx : FnCtx) (env : Env)
    {s t : Arm.ArmState} {v : Clif.Val} {off : Nat}
    (harg : StackArgAt v off s)
    (hrun : Star (fun u w : Arm.ArmState =>
      ∃ dst d : Nat, d < 32 ∧ Arm.CheckSPAlignment u ∧
        Arm.mem_separate (spv u + BitVec.ofNat 64 off)
          (spv u + BitVec.ofNat 64 off + BitVec.ofNat 64 (v.ty.bytes - 1))
          (spv u + BitVec.ofNat 64 dst) (spv u + BitVec.ofNat 64 dst + 15#64) ∧
        execMInst ctx env (.store .fpuStore128 (.v d) (.spOffset dst) trustedFlags) u = some w) s t) :
    StackArgAt v off t := by
  induction hrun with
  | refl => exact harg
  | step hstep _ ih =>
    obtain ⟨dst, d, hd, halign, hsep, hexec⟩ := hstep
    have hfit := harg.fits
    exact ih (qStackArg_store_keeps_disjoint ctx env halign hd harg (by omega) hsep hexec)

/-- When the remaining Q stores come from the checked outgoing layout,
separation for the already written head slot follows from `slotsOk`. -/
theorem qStackArg_checked_suffix_keeps (ctx : FnCtx) (env : Env)
    {s t : Arm.ArmState} {v : Clif.Val} {off lo area : Nat} {rest : List (Nat × Nat)}
    (harg : StackArgAt v off s) (hbytes : 0 < v.ty.bytes)
    (hl : slotsOk ((off, v.ty.bytes) :: rest) lo area = true)
    (hrun : Star (fun u w : Arm.ArmState =>
      ∃ dst d : Nat, (dst, 16) ∈ rest ∧ d < 32 ∧ Arm.CheckSPAlignment u ∧
        (spv u).toNat + area ≤ 2 ^ 64 ∧
        execMInst ctx env (.store .fpuStore128 (.v d) (.spOffset dst) trustedFlags) u = some w) s t) :
    StackArgAt v off t := by
  apply qStackArg_store_suffix_keeps ctx env harg
  clear harg
  induction hrun with
  | refl => exact .refl _
  | @step u w z hstep _ ih =>
    obtain ⟨dst, d, hm, hd, ha, hf, he⟩ := hstep
    have hs := outgoingSlots_head_separate (spv u) hl hf hbytes hm (by decide : 0 < 16)
    refine .step ⟨dst, d, hd, ha, ?_, he⟩ ih
    simpa only [Nat.reduceSub] using hs

/-- A Q-store suffix emitted for the remaining argument rows cannot alter
the prepared head argument. The offset membership comes from the emitted
instruction, not a separately supplied set of write addresses. -/
theorem qStackArg_emitted_suffix_keeps (ctx : FnCtx) (env : Env)
    {s t : Arm.ArmState} {v : Clif.Val} {off lo area : Nat}
    {locs : List ArgLoc} {regs : List Reg} {bytes : List Nat}
    (harg : StackArgAt v off s) (hbytes : 0 < v.ty.bytes)
    (hl : slotsOk ((off, v.ty.bytes) :: stackSlots locs bytes) lo area = true)
    (hrun : Star (fun u w : Arm.ArmState =>
      ∃ dst d : Nat, d < 32 ∧ Arm.CheckSPAlignment u ∧ (spv u).toNat + area ≤ 2 ^ 64 ∧
        let i := MInst.store .fpuStore128 (.v d) (.spOffset dst) trustedFlags
        i ∈ nativeArgStores ((locs.zip regs).zip bytes) ∧ execMInst ctx env i u = some w) s t) :
    StackArgAt v off t := by
  apply qStackArg_checked_suffix_keeps ctx env harg hbytes hl
  clear harg
  induction hrun with
  | refl => exact .refl _
  | step hstep _ ih =>
    obtain ⟨dst, d, hd, ha, hf, hm, he⟩ := hstep
    exact .step ⟨dst, d, nativeArgStores_q_slot hm, hd, ha, hf, he⟩ ih

/-- The generated stack row chooses its store width before allocation. All
supported scalar branches and the Q branch write the low `bytes * 8` bits. -/
theorem nativeArgStore_step {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefinesR Rd F ctx.slotBase syms base)
    (hFP : MemRefinesFP Rd F ctx.slotBase base) {off x bytes : Nat} {cls : RegClass}
    (hwidth : (cls = .int ∧ (bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8)) ∨
      (cls = .float ∧ (bytes = 4 ∨ bytes = 8 ∨ bytes = 16)))
    (v : CV) (w : Arm.ArmState) (hav : Avoids F bytes (spOf w + BitVec.ofNat 64 off)) :
    ∃ w', (∀ i ∈ nativeArgStores [((.stack off, .vreg x cls), bytes)],
      withQMem F Rd ctx base i [v] w = some ([], w', .next)) ∧
      SameWorld F w'
        (Arm.write_mem_bytes bytes (spOf w + BitVec.ofNat 64 off) (v.setWidth (bytes * 8)) w) := by
  have ha : amodeAddr ctx.slotBase (.spOffset (off : Int)) bytes [] w =
      some (spOf w + BitVec.ofNat 64 off) := by simp [amodeAddr]
  rcases hwidth with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · have hsmall : bytes * 8 ≤ 64 := by rcases hb with rfl | rfl | rfl | rfl <;> decide
    have hlo : (lo64 v).setWidth (bytes * 8) = v.setWidth (bytes * 8) := by
      simp only [lo64]; rw [BitVec.setWidth_setWidth_of_le _ hsmall]
    have hs : (storeOpOfBytes bytes).bytes = bytes := by
      rcases hb with rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨w', hstep, hworld⟩ := hM.2.1 (storeOpOfBytes bytes) x (.spOffset (off : Int))
      trustedFlags v [] w _ (by rcases hb with rfl | rfl | rfl | rfl <;> simp [storeOpOfBytes])
      (by simpa only [hs] using ha) (by simpa only [hs] using hav)
    rw [hs, hlo] at hworld
    refine ⟨w', ?_, hworld⟩
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp [nativeArgStores, stackArgStore, Reg.homeCls, storeOpOfBytes, withQMem] at hstep ⊢ <;> exact hstep
  · rcases hb with rfl | rfl | rfl
    · obtain ⟨w', hs, hw⟩ := hFP.2 .size32 x (.spOffset off) trustedFlags v [] w _ (.inl rfl) ha hav
      refine ⟨w', ?_, hw⟩
      simpa [nativeArgStores, stackArgStore, Reg.homeCls, withQMem] using hs
    · obtain ⟨w', hs, hw⟩ := hFP.2 .size64 x (.spOffset off) trustedFlags v [] w _ (.inr rfl) ha hav
      refine ⟨w', ?_, hw⟩
      simpa [nativeArgStores, stackArgStore, Reg.homeCls, withQMem] using hs
    · obtain ⟨w', hs, hw⟩ := withQMem_store F Rd ctx base x (.spOffset off) trustedFlags v [] w _ ha hav
      refine ⟨w', ?_, by simpa only [BitVec.setWidth_eq] using hw⟩
      simpa [nativeArgStores] using hs

/-- Execute an emitted mixed-width stack row before the remaining fragment.
Only memory changes: the virtual register environment is passed through. -/
theorem seqRun_nativeArgStore_cons {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefinesR Rd F ctx.slotBase syms base)
    (hFP : MemRefinesFP Rd F ctx.slotBase base) {off x bytes : Nat} {cls : RegClass}
    (hwidth : (cls = .int ∧ (bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8)) ∨
      (cls = .float ∧ (bytes = 4 ∨ bytes = 8 ∨ bytes = 16)))
    (ρ : Nat → CV) (w : Arm.ArmState) (rest : List MInst)
    (hav : Avoids F bytes (spOf w + BitVec.ofNat 64 off)) :
    ∃ w', SameWorld F w' (Arm.write_mem_bytes bytes (spOf w + BitVec.ofNat 64 off)
        ((ρ x).setWidth (bytes * 8)) w) ∧
      seqRun (withQMem F Rd ctx base)
        (nativeArgStores [((.stack off, .vreg x cls), bytes)] ++ rest) ρ w =
      (seqRun (withQMem F Rd ctx base) rest ρ w').map SeqEnd.succ := by
  let i := if bytes = 16 then
      MInst.store .fpuStore128 (.vreg x cls) (.spOffset off) trustedFlags
    else stackArgStore (.vreg x cls) bytes (.spOffset off)
  have hi : nativeArgStores [((.stack off, .vreg x cls), bytes)] = [i] := by
    by_cases h : bytes = 16 <;> simp [nativeArgStores, i, h]
  obtain ⟨w', hs, hw⟩ := nativeArgStore_step hM hFP (x := x) hwidth (ρ x) w hav
  have hstep := hs i (by simp [hi])
  have hop : i.operands = .ok #[(⟨x, cls, .use, .early, .reg⟩ : Operand)] := by
    by_cases h : bytes = 16
    · simp only [i, h, ite_true]; rfl
    · simp only [i, h, ite_false, stackArgStore]
      cases cls <;> rfl
  have huse : vuses #[(⟨x, cls, .use, .early, .reg⟩ : Operand)] ρ = [ρ x] := rfl
  refine ⟨w', hw, ?_⟩
  simp only [hi, List.cons_append, List.nil_append, seqRun, hop, huse, hstep]
  simp [Operand.isDef, vdefUpd, writeV]

/-- Execute the ordered outgoing stack rows, writing every argument's exact
payload and retaining the caller's non-outgoing memory relation. -/
theorem nativeArgStores_run {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} {MR : MemRelT} {area : Nat}
    (hM : MemRefinesR Rd F ctx.slotBase syms base) (hFP : MemRefinesFP Rd F ctx.slotBase base)
    (hMR : MRStable F MR) (hOut : OutArgsOk F area MR) (cls : Nat → RegClass) (ρ : Nat → CV) :
    ∀ (rows : List (Nat × Nat × Nat)) (lo : Nat) (sl : List (Clif.SlotId × Nat))
      (cm : Clif.Mem) (w : Arm.ArmState),
      slotsOk (rows.map fun e => (e.1, e.2.2)) lo area = true →
      (∀ e ∈ rows, (cls e.2.1 = .int ∧ (e.2.2 = 1 ∨ e.2.2 = 2 ∨ e.2.2 = 4 ∨ e.2.2 = 8)) ∨
        (cls e.2.1 = .float ∧ (e.2.2 = 4 ∨ e.2.2 = 8 ∨ e.2.2 = 16))) →
      MR sl cm w →
      ∃ w', seqRun (withQMem F Rd ctx base)
          (nativeArgStores (rows.map fun (off, x, b) => ((.stack off, .vreg x (cls x)), b))) ρ w =
          some (.fall ρ w') ∧ MR sl cm w' ∧ spOf w' = spOf w ∧
        (∀ e ∈ rows, Arm.read_mem_bytes e.2.2 (spOf w + BitVec.ofNat 64 e.1) w' =
          (ρ e.2.1).setWidth (e.2.2 * 8)) ∧
        (∀ k, k < lo → k < area →
          w'.mem (spOf w + BitVec.ofNat 64 k) = w.mem (spOf w + BitVec.ofNat 64 k))
  | [], _, _, _, w, _, _, hmem => ⟨w, rfl, hmem, rfl, by simp, fun _ _ _ => rfl⟩
  | (off, x, b) :: rows, lo, sl, cm, w, hl, hw, hmem => by
    simp only [List.map_cons, slotsOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨hlo, hend⟩, htail⟩ := hl
    have hform := hw (off, x, b) List.mem_cons_self
    change (cls x = .int ∧ (b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8)) ∨
      (cls x = .float ∧ (b = 4 ∨ b = 8 ∨ b = 16)) at hform
    have hpos : 0 < b := by
      rcases hform with ⟨_, h | h | h | h⟩ | ⟨_, h | h | h⟩ <;> omega
    obtain ⟨h64, hav, hW⟩ := hOut sl cm w hmem
    have havoid : Avoids F b (spOf w + BitVec.ofNat 64 off) := fun k hk => by
      rw [add_ofNat_add]
      exact hav (off + k) (by omega)
    let tail := nativeArgStores (rows.map fun (off, x, b) => ((.stack off, .vreg x (cls x)), b))
    obtain ⟨w1, hw1, hstep⟩ := seqRun_nativeArgStore_cons hM hFP (x := x) hform ρ w tail havoid
    have hmem1 : MR sl cm w1 := hMR _ _ _ _ (SameWorld.nf hw1) (hW off b _ hend)
    have hsp1 : spOf w1 = spOf w := by
      simp only [spOf]
      rw [hw1.1 (.GPR 31#5) (by simp [Masked]), Arm.r_of_write_mem_bytes]
    obtain ⟨w', hrun, hmem', hsp', hreads, hbelow⟩ :=
      nativeArgStores_run hM hFP hMR hOut cls ρ rows (off + b) sl cm w1 htail
        (fun e he => hw e (List.mem_cons_of_mem _ he)) hmem1
    rw [hsp1] at hreads hbelow
    have hw1m : ∀ k, k < area → w1.mem (spOf w + BitVec.ofNat 64 k) =
        (Arm.write_mem_bytes b (spOf w + BitVec.ofNat 64 off) ((ρ x).setWidth (b * 8)) w).mem
          (spOf w + BitVec.ofNat 64 k) := fun k hk => hw1.2.1 _ (hav k hk)
    refine ⟨w', ?_, hmem', hsp'.trans hsp1, ?_, ?_⟩
    · have hsplit : nativeArgStores (((.stack off, .vreg x (cls x)), b) ::
          rows.map (fun (o, y, n) => ((.stack o, .vreg y (cls y)), n))) =
          nativeArgStores [((.stack off, .vreg x (cls x)), b)] ++ tail := by
        unfold tail nativeArgStores
        rw [← List.filterMap_append]
        rfl
      simp only [List.map_cons]
      rw [hsplit, hstep, show seqRun (withQMem F Rd ctx base) tail ρ w1 = _ from hrun]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · show Arm.read_mem_bytes b (spOf w + BitVec.ofNat 64 off) w' = (ρ x).setWidth (b * 8)
        rw [← Arm.read_mem_bytes_of_write_mem_bytes_same (n := b) (addr := spOf w + BitVec.ofNat 64 off)
          (v := (ρ x).setWidth (b * 8)) (s := w) (by omega)]
        apply read_mem_bytes_congr
        intro k hk
        rw [add_ofNat_add, hbelow (off + k) (by omega) (by omega), hw1m (off + k) (by omega)]
      · exact hreads e he
    · intro k hk hka
      rw [hbelow k (by omega) hka, hw1m k hka]
      apply writeBytes_mem_ne
      intro j hj he
      rw [add_ofNat_add] at he
      exact add_ofNat_ne (k := k) (k' := off + j) (by omega) (by omega) (by omega) he

/-- Run exactly the stores selected by the native call-argument constructor,
using its checked layout rather than a separately chosen store schedule. -/
theorem nativeArgStores_run_layout {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} {MR : MemRelT} {area : Nat}
    (hM : MemRefinesR Rd F ctx.slotBase syms base) (hFP : MemRefinesFP Rd F ctx.slotBase base)
    (hMR : MRStable F MR) (hOut : OutArgsOk F area MR) (cls : Nat → RegClass) (ρ : Nat → CV)
    (locs : List ArgLoc) (args bytes : List Nat) (hlen : locs.length = args.length)
    (hl : slotsOk (stackSlots locs bytes) 0 area = true)
    (hform : ∀ e ∈ stackEnts ((locs.zip args).zip bytes),
      (cls e.2.1 = .int ∧ (e.2.2 = 1 ∨ e.2.2 = 2 ∨ e.2.2 = 4 ∨ e.2.2 = 8)) ∨
      (cls e.2.1 = .float ∧ (e.2.2 = 4 ∨ e.2.2 = 8 ∨ e.2.2 = 16)))
    {sl : List (Clif.SlotId × Nat)} {cm : Clif.Mem} {w : Arm.ArmState} (hm : MR sl cm w) :
    ∃ w', seqRun (withQMem F Rd ctx base)
        (nativeArgStores ((locs.zip (args.map fun x => .vreg x (cls x))).zip bytes)) ρ w =
        some (.fall ρ w') ∧ MR sl cm w' ∧ spOf w' = spOf w ∧
      ∀ e ∈ stackEnts ((locs.zip args).zip bytes),
        Arm.read_mem_bytes e.2.2 (spOf w + BitVec.ofNat 64 e.1) w' =
          (ρ e.2.1).setWidth (e.2.2 * 8) := by
  obtain ⟨w', hr, hm', hs, hbytes, _⟩ :=
    nativeArgStores_run hM hFP hMR hOut cls ρ (stackEnts ((locs.zip args).zip bytes))
      0 sl cm w (by rwa [stackEnts_slots_of_length _ _ _ hlen]) hform hm
  refine ⟨w', ?_, hm', hs, hbytes⟩
  rw [zip3_map, nativeArgStores_map]
  exact hr

private theorem nativeStoreOperands (cls : Nat → RegClass) :
    ∀ (rows : List (Nat × Nat × Nat)),
      (∀ e ∈ rows, e.2.2 = 16 → cls e.2.1 = .float) →
      ∀ m ∈ nativeArgStores (rows.map fun (off, x, b) => ((.stack off, .vreg x (cls x)), b)),
        ∃ e ∈ rows, m.operands = .ok #[⟨e.2.1, cls e.2.1, .use, .early, .reg⟩]
  | [], _, m, hm => by simp [nativeArgStores] at hm
  | (off, x, b) :: rows, hc, m, hm => by
    have he : nativeArgStores (((off, x, b) :: rows).map
        fun (off, x, b) => ((.stack off, .vreg x (cls x)), b)) =
        (if b = 16 then MInst.store .fpuStore128 (.vreg x (cls x)) (.spOffset off) trustedFlags
          else stackArgStore (.vreg x (cls x)) b (.spOffset off)) ::
        nativeArgStores (rows.map fun (off, x, b) => ((.stack off, .vreg x (cls x)), b)) := by
      by_cases hb : b = 16 <;> simp [nativeArgStores, hb]
    rw [he, List.mem_cons] at hm
    rcases hm with rfl | hm
    · refine ⟨(off, x, b), List.mem_cons_self, ?_⟩
      by_cases hb : b = 16
      · have hf := hc (off, x, b) List.mem_cons_self hb
        simp only [hb, hf, ite_true]
        rfl
      · simpa [hb, argStoreC] using operands_argStoreC cls (off, x, b)
    · obtain ⟨e, he, hop⟩ :=
        nativeStoreOperands cls rows (fun e he => hc e (List.mem_cons_of_mem _ he)) m hm
      exact ⟨e, List.mem_cons_of_mem _ he, hop⟩

/-- The generated store prefix reads only source call arguments and defines
no virtual registers. This is the footprint needed by alias transport. -/
theorem nativeArgStores_footprint (cls : Nat → RegClass)
    (locs : List ArgLoc) (args bytes : List Nat)
    (hc : ∀ e ∈ stackEnts ((locs.zip args).zip bytes), e.2.2 = 16 → cls e.2.1 = .float)
    {m : MInst} (hm : m ∈ nativeArgStores ((locs.zip (args.map fun x => .vreg x (cls x))).zip bytes)) :
    vdefs m = [] ∧ ∀ x ∈ vuseNums m, x ∈ args := by
  rw [zip3_map, nativeArgStores_map] at hm
  obtain ⟨e, he, hop⟩ := nativeStoreOperands cls _ hc m hm
  refine ⟨by simp [vdefs, hop, Operand.isDef], ?_⟩
  intro x hx
  have h : x = e.2.1 := by simpa [vuseNums, hop, Operand.isUse] using hx
  rw [h]
  exact map_zip_args (mem_args_of_stackEnts he)

/-- Execute the checked outgoing store prefix and the mixed-class direct
call as one fragment. The call contract sees the actual post-store world
and its exact outgoing stack image, not an independently chosen world. -/
theorem nativeDirectCall_seqRun {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} {MR : MemRelT} {area : Nat}
    (hM : MemRefinesR Rd F ctx.slotBase syms base) (hFP : MemRefinesFP Rd F ctx.slotBase base)
    (hMR : MRStable F MR) (hOut : OutArgsOk F area MR)
    (cls : Nat → RegClass) (ρ : Nat → CV) (locs : List ArgLoc) (args bytes : List Nat)
    (hlen : locs.length = args.length) (hl : slotsOk (stackSlots locs bytes) 0 area = true)
    (hform : ∀ e ∈ stackEnts ((locs.zip args).zip bytes),
      (cls e.2.1 = .int ∧ (e.2.2 = 1 ∨ e.2.2 = 2 ∨ e.2.2 = 4 ∨ e.2.2 = 8)) ∨
      (cls e.2.1 = .float ∧ (e.2.2 = 4 ∨ e.2.2 = 8 ∨ e.2.2 = 16)))
    {name : String} {L : List (Nat × RegClass × Reg)} {D : List (Reg × Nat × RegClass)}
    {sl : List (Clif.SlotId × Nat)} {cm cm' : Clif.Mem} {w : Arm.ArmState} {vals : List Clif.Val}
    (hm : MR sl cm w) (hvals : vals.length = D.length)
    (hcall : ∀ mid, MR sl cm mid → spOf mid = spOf w →
      (∀ e ∈ stackEnts ((locs.zip args).zip bytes),
        Arm.read_mem_bytes e.2.2 (spOf w + BitVec.ofNat 64 e.1) mid =
          (ρ e.2.1).setWidth (e.2.2 * 8)) →
      ∃ outs t, withQMem F Rd ctx base (.call ⟨.sym name, argPairsC L, callDefsC D⟩)
        (L.map (ρ ·.1)) mid = some (outs, t, .next) ∧ AllHold vals outs ∧ MR sl cm' t) :
    ∃ outs t, seqRun (withQMem F Rd ctx base)
      (nativeArgStores ((locs.zip (args.map fun x => .vreg x (cls x))).zip bytes) ++
        [MInst.call ⟨.sym name, argPairsC L, callDefsC D⟩]) ρ w =
        some (.fall (writeV ρ ((callDefOpsC D).zip outs)) t) ∧ AllHold vals outs ∧ MR sl cm' t := by
  obtain ⟨mid, hstores, hmid, hsp, hreads⟩ :=
    nativeArgStores_run_layout hM hFP hMR hOut cls ρ locs args bytes hlen hl hform hm
  obtain ⟨outs, t, hs, hhold, ht⟩ := hcall mid hmid hsp hreads
  exact ⟨outs, t, seqRun_append_fall' _ hstores (seqRun_call_symC hs (hhold.1.symm.trans hvals)),
    hhold, ht⟩

/-- The native direct call satisfies the ordinary statement contract once
the linked callee interpretation supplies the call result and memory. -/
theorem nativeDirectCall_lowerInstOk {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} {MR : MemRelT} {area : Nat} {env : Clif.Env} {p : Clif.Program}
    {lctx : Ctx} {fn : Clif.FnRef} {name : String} {results : List Nat}
    (hM : MemRefinesR Rd F ctx.slotBase syms base) (hFP : MemRefinesFP Rd F ctx.slotBase base)
    (hMR : MRStable F MR) (hOut : OutArgsOk F area MR)
    (cls : Nat → RegClass) (locs : List ArgLoc) (args bytes : List Nat)
    (hlen : locs.length = args.length) (hl : slotsOk (stackSlots locs bytes) 0 area = true)
    (hform : ∀ e ∈ stackEnts ((locs.zip args).zip bytes),
      (cls e.2.1 = .int ∧ (e.2.2 = 1 ∨ e.2.2 = 2 ∨ e.2.2 = 4 ∨ e.2.2 = 8)) ∨
      (cls e.2.1 = .float ∧ (e.2.2 = 4 ∨ e.2.2 = 8 ∨ e.2.2 = 16)))
    {st st' : LState} {pins : List Reg} {cs : List RegClass}
    (hps : pins.length = cs.length) (hfresh : st'.nextVreg = st.nextVreg + cs.length)
    (hcall : let L := liftC cls (regPairsOf ((locs.zip args).zip bytes))
     let D := outDefsC st.nextVreg pins cs
     ∀ fr cm ρ vals cm', fr.func = lctx.func → ValsHeld fr ρ → DFGCons lctx fr →
       instOutcome env p fr cm (.call fn args) = .ok (vals, cm') →
       vals.length = cs.length ∧ ∀ mid, MR fr.slots cm mid →
         (∀ e ∈ stackEnts ((locs.zip args).zip bytes),
           Arm.read_mem_bytes e.2.2 (spOf mid + BitVec.ofNat 64 e.1) mid =
             (ρ e.2.1).setWidth (e.2.2 * 8)) →
         ∃ outs t, withQMem F Rd ctx base (.call ⟨.sym name, argPairsC L, callDefsC D⟩)
           (L.map (ρ ·.1)) mid = some (outs, t, .next) ∧ AllHold vals outs ∧ MR fr.slots cm' t) :
    LowerInstOkR Rd (withQMem F Rd ctx base) MR env p lctx (.call fn args) results st
      (outRegsC st cs) st'
      (nativeArgStores ((locs.zip (args.map fun x => .vreg x (cls x))).zip bytes) ++
        [MInst.call ⟨.sym name, argPairsC (liftC cls (regPairsOf ((locs.zip args).zip bytes))),
          callDefsC (outDefsC st.nextVreg pins cs)⟩]) := by
  have hc : ∀ e ∈ stackEnts ((locs.zip args).zip bytes), e.2.2 = 16 → cls e.2.1 = .float := by
    intro e he hb
    rcases hform e he with ⟨_, h⟩ | ⟨h, _⟩
    · omega
    · exact h
  refine ⟨by omega, ?_, ?_⟩
  · intro m hm d hd
    rcases List.mem_append.mp hm with hm | hm
    · rw [(nativeArgStores_footprint cls locs args bytes hc hm).1] at hd
      cases hd
    · obtain rfl := List.mem_singleton.mp hm
      rw [vdefs_call_symC, outDefsC_vregs _ hps] at hd
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      simp only [List.mem_range] at hj
      omega
  · intro fr cm ρ w hfr hv hd hm _
    split
    · rename_i vals cm' hs
      obtain ⟨_, inputs, _, _, hget, _, _, _, _⟩ := instOutcome_call_ok hs
      obtain ⟨hval, hcallee⟩ := hcall fr cm ρ vals cm' hfr hv hd hs
      obtain ⟨outs, t, hrun, hout, hmem⟩ :=
        nativeDirectCall_seqRun hM hFP hMR hOut cls ρ locs args bytes hlen hl hform hm
          (by simpa [outDefsC_length _ hps] using hval)
          (fun mid hmid hsp hreads => hcallee mid hmid (by simpa only [hsp] using hreads))
      refine ⟨?_, _, t, hrun, .inr (resultsHeld_callC hps hval hout), hmem⟩
      intro m hmem x hx
      apply Or.inr
      apply usesOk_args hget
      rcases List.mem_append.mp hmem with hm | hm
      · exact (nativeArgStores_footprint cls locs args bytes hc hm).2 x hx
      · obtain rfl := List.mem_singleton.mp hm
        rw [vuseNums_call_symC, liftC_fst] at hx
        exact map_zip_args (mem_args_of_regPairs hx)
    · intro h
      simp [explicitTrapInst] at h
    · trivial

/-- The generated 16-byte outgoing row consumes a whole virtual SIMD value,
does not define a register, and passes the updated world to the rest of the
call fragment. -/
theorem seqRun_nativeQArgStore_cons {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (off x : Nat) (ρ : Nat → CV) (w : Arm.ArmState) (rest : List MInst)
    (hav : Avoids F 16 (spOf w + BitVec.ofNat 64 off)) :
    ∃ w', SameWorld F w' (Arm.write_mem_bytes 16 (spOf w + BitVec.ofNat 64 off) (ρ x) w) ∧
      seqRun (withQMem F Rd ctx base)
        (nativeArgStores [((.stack off, .vreg x .float), 16)] ++ rest) ρ w =
      (seqRun (withQMem F Rd ctx base) rest ρ w').map SeqEnd.succ := by
  let i := MInst.store .fpuStore128 (.vreg x .float) (.spOffset off) trustedFlags
  have ha : amodeAddr ctx.slotBase (.spOffset (off : Int)) 16 [] w =
      some (spOf w + BitVec.ofNat 64 off) := by simp [amodeAddr]
  obtain ⟨w', hs, hw⟩ := withQMem_store F Rd ctx base x (.spOffset off)
    trustedFlags (ρ x) [] w _ ha hav
  have hop : i.operands = .ok #[(⟨x, .float, .use, .early, .reg⟩ : Operand)] := rfl
  have huse : vuses #[(⟨x, .float, .use, .early, .reg⟩ : Operand)] ρ = [ρ x] := rfl
  refine ⟨w', hw, ?_⟩
  change seqRun (withQMem F Rd ctx base) (i :: rest) ρ w = _
  change withQMem F Rd ctx base i [ρ x] w = some ([], w', .next) at hs
  simp only [seqRun, hop, huse, hs]
  simp [Operand.isDef, vdefUpd, writeV]

/-- Compose the outgoing store with the callee's actual incoming Q load across a
call transfer that writes PC and LR. No preservation of SIMD registers is assumed. -/
theorem qStackArg_call {v : Clif.Val} {off src dst K : Nat} (hb : v.ty.bytes = 16)
    (hs : src < 32) (hd : dst < 32) (ctx : FnCtx) (env : Env)
    (caller : Arm.ArmState) (halign : Arm.CheckSPAlignment caller)
    (hv : VHolds v (regVal caller (.v src)))
    (hfit : (spv caller).toNat + off + 16 ≤ 2 ^ 64)
    (hnc : ∀ k < 16, ¬ CodeAddr caller (spv caller + BitVec.ofNat 64 (off + k))) :
    ∃ stored, execMInst ctx env (.store .fpuStore128 (.v src) (.spOffset off) trustedFlags)
      caller = some stored ∧
      ∀ (pc lr : BitVec 64) (af : AFunc) (body : Arm.ArmState),
        let entry := Arm.w .PC pc (Arm.w (.GPR 30#5) lr stored)
        BodyEntry af entry body → af.frame = true →
        StackAvail K af entry →
        Arm.CheckSPAlignment body →
        ∃ loaded, execMInst ctx env (.load .fpuLoad128 (.v dst)
          (.fpOffset (16 + (off : Int))) trustedFlags) body = some loaded ∧
          VHolds v (regVal loaded (.v dst)) := by
  obtain ⟨stored, hstore, harg⟩ := qStackArg_store_entry ctx env caller halign hs hb hv hfit hnc
  refine ⟨stored, hstore, fun pc lr af body hentry hframe hroom ha => ?_⟩
  apply qStackArg_load_entry hentry hframe hroom ha ctx env hd hb
  exact stackArgAt_of_callState harg (by simp [spv, Arm.r_of_w_different])
    (by simp [Arm.ArmState.mem_w_eq_mem]) (by simp [Arm.w_program])

/-- A relocated direct call word preserves the prepared Q stack argument. -/
theorem stackArgAt_blWord {v : Clif.Val} {off : Nat} {s : Arm.ArmState}
    (h : StackArgAt v off s) {d : Int} (hd : BinCheck.blRange d = true) :
    ∃ a, Arm.decode_raw_inst (BinCheck.blW d) = some a ∧
      StackArgAt v off (Arm.exec_inst a s) := by
  obtain ⟨hdecode, hstep⟩ := ExecWords.blW_exec hd
  refine ⟨_, hdecode, ?_⟩
  rw [hstep]
  exact stackArgAt_of_callState h (by simp [spv, Arm.r_of_w_different])
    (by simp [Arm.ArmState.mem_w_eq_mem]) (by simp [Arm.w_program])

private theorem encodedBlr_exec (env : Env) {n : Nat} (hn : n ≤ 30) :
    ∃ a, (Insn.blr (.x n)).toArmInst env = .ok a ∧ ∀ s,
      Arm.exec_inst a s = Arm.w .PC (Arm.r (.GPR (rnum n)) s)
        (Arm.w (.GPR 30#5) (Arm.r .PC s + 4) s) := by
  let a := Arm.ArmInst.BR (.Uncond_branch_reg
    { opc := 1, op2 := 31, op3 := 0, Rn := BitVec.ofNat 5 n, op4 := 0 })
  have hdecode : (Insn.blr (.x n)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Reg.encZR, hn, Arm.ArmInst.norm, Functor.map,
      Except.map, bind, Except.bind, pure, Except.pure]
  refine ⟨a, hdecode, fun s => ?_⟩
  have hn' : (BitVec.ofNat 5 n).toNat < 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ExecWords.blr_exec _ hn' s

/-- An encoded indirect call preserves a prepared stack argument. -/
theorem stackArgAt_blr {v : Clif.Val} {off : Nat} {s : Arm.ArmState}
    (h : StackArgAt v off s) (env : Env) {n : Nat} (hn : n ≤ 30) :
    ∃ a, (Insn.blr (.x n)).toArmInst env = .ok a ∧ StackArgAt v off (Arm.exec_inst a s) := by
  obtain ⟨a, hdecode, hstep⟩ := encodedBlr_exec env hn
  refine ⟨a, hdecode, ?_⟩
  rw [hstep]
  exact stackArgAt_of_callState h (by simp [spv, Arm.r_of_w_different])
    (by simp [Arm.ArmState.mem_w_eq_mem]) (by simp [Arm.w_program])

/-- Whole-signature argument placement for the opt-in native ABI. Exact layout
and argument counts rule out a vacuously true truncated zip. -/
def NativeQArgsIn (sig : Clif.Signature) (args : List Clif.Val) (s : Arm.ArmState) : Prop :=
  ∃ locs area, sigArgLocsWithQMem true sig = .ok (locs, area) ∧
    args.map Clif.Val.ty = sig.params.map Clif.AbiParam.ty ∧ locs.length = args.length ∧
    ∀ loc v, (loc, v) ∈ locs.zip args → match loc with
      | .reg r => VHolds v (regVal s r)
      | .stack off => StackArgAt v off s

/-- Assemble the native call boundary from checked register operands and
the outgoing stack image. Filter stack rows out of the register operands
without losing the correspondence between each ABI pin and its source value. -/
theorem nativeQArgsIn_of_call_rows {sig : Clif.Signature} {args : List Clif.Val}
    {s : Arm.ArmState} {locs : List ArgLoc} {area : Nat}
    (hl : sigArgLocsWithQMem true sig = .ok (locs, area))
    (ht : args.map Clif.Val.ty = sig.params.map Clif.AbiParam.ty)
    (hlen : locs.length = args.length)
    (huses : let regs := (locs.zip args).filterMap fun (loc, v) =>
        match loc with | .reg r => some (r, v) | .stack _ => none
      AllHold (regs.map Prod.snd) (regs.map fun p => regVal s p.1))
    (hstack : ∀ off v, (.stack off, v) ∈ locs.zip args → StackArgAt v off s) :
    NativeQArgsIn sig args s := by
  refine ⟨locs, area, hl, ht, hlen, ?_⟩
  intro loc v hm
  cases loc with
  | reg r =>
    let regs := (locs.zip args).filterMap fun (loc, v) =>
      match loc with | .reg p => some (p, v) | .stack _ => none
    have hm' : (r, v) ∈ regs := List.mem_filterMap.mpr ⟨(.reg r, v), hm, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm'
    change AllHold (regs.map Prod.snd) (regs.map fun p => regVal s p.1) at huses
    refine huses.2 i v (regVal s r) ?_ ?_
    · simp only [List.getElem?_map, hi, Option.map_some]
    · simp only [List.getElem?_map, hi, Option.map_some]
  | stack off => exact hstack off v hm

/-- Interpret each stack row of the symbolic outgoing store image as the
corresponding typed ABI argument, independently of register placement. -/
theorem nativeStackArgs_of_outgoing_reads {args : List Clif.Val}
    {s : Arm.ArmState} {locs : List ArgLoc} {area : Nat} {ids bytes : List Nat} {ρ : Nat → CV}
    (hids : ids.length = args.length)
    (hbytes : bytes = args.map (fun v => v.ty.bytes))
    (hplace : slotsOk (stackSlots locs bytes) 0 area = true)
    (hfit : (spv s).toNat + area ≤ 2 ^ 64)
    (hvals : ∀ (i x : Nat) v, ids[i]? = some x → args[i]? = some v →
      VHolds v (ρ x) ∧ v.ty.width ≤ v.ty.bytes * 8)
    (hcode : ∀ off v, (.stack off, v) ∈ locs.zip args →
      ∀ k < v.ty.bytes, ¬ CodeAddr s (spv s + BitVec.ofNat 64 (off + k)))
    (hreads : ∀ e ∈ stackEnts ((locs.zip ids).zip bytes),
      Arm.read_mem_bytes e.2.2 (spv s + BitVec.ofNat 64 e.1) s =
        (ρ e.2.1).setWidth (e.2.2 * 8)) :
    ∀ off v, (.stack off, v) ∈ locs.zip args → StackArgAt v off s := by
  intro off v hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨hlo, hv⟩ := List.getElem?_zip_eq_some.mp hi
  have hid : i < ids.length := by rw [hids]; exact (List.getElem?_eq_some_iff.mp hv).1
  let x := ids[i]'hid
  have hx : ids[i]? = some x := List.getElem?_eq_getElem hid
  have hb : bytes[i]? = some v.ty.bytes := by rw [hbytes, List.getElem?_map, hv]; rfl
  have hrow : (off, x, v.ty.bytes) ∈ stackEnts ((locs.zip ids).zip bytes) :=
    List.mem_filterMap.mpr ⟨((.stack off, x), v.ty.bytes),
      List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
        ⟨List.getElem?_zip_eq_some.mpr ⟨hlo, hx⟩, hb⟩⟩, rfl⟩
  have hslot : (off, v.ty.bytes) ∈ stackSlots locs bytes :=
    List.mem_filterMap.mpr ⟨(.stack off, v.ty.bytes),
      List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hlo, hb⟩⟩, rfl⟩
  have hend := (slotsOk_bound _ _ _ hplace _ hslot).2
  obtain ⟨hval, hwidth⟩ := hvals i x v hx hv
  refine ⟨by omega, hcode off v hm, ?_⟩
  rw [hreads _ hrow, BitVec.setWidth_setWidth_of_le _ hwidth]
  exact hval

/-- Interpret the symbolic outgoing store image and register rows as the
callee's complete native ABI input. -/
theorem nativeQArgsIn_of_outgoing_reads {sig : Clif.Signature} {args : List Clif.Val}
    {s : Arm.ArmState} {locs : List ArgLoc} {area : Nat} {ids bytes : List Nat} {ρ : Nat → CV}
    (hl : sigArgLocsWithQMem true sig = .ok (locs, area))
    (ht : args.map Clif.Val.ty = sig.params.map Clif.AbiParam.ty)
    (hlen : locs.length = args.length) (hids : ids.length = args.length)
    (hbytes : bytes = args.map (fun v => v.ty.bytes))
    (hplace : slotsOk (stackSlots locs bytes) 0 area = true)
    (hfit : (spv s).toNat + area ≤ 2 ^ 64)
    (huses : let regs := (locs.zip args).filterMap fun (loc, v) =>
        match loc with | .reg r => some (r, v) | .stack _ => none
      AllHold (regs.map Prod.snd) (regs.map fun p => regVal s p.1))
    (hvals : ∀ (i x : Nat) v, ids[i]? = some x → args[i]? = some v →
      VHolds v (ρ x) ∧ v.ty.width ≤ v.ty.bytes * 8)
    (hcode : ∀ off v, (.stack off, v) ∈ locs.zip args →
      ∀ k < v.ty.bytes, ¬ CodeAddr s (spv s + BitVec.ofNat 64 (off + k)))
    (hreads : ∀ e ∈ stackEnts ((locs.zip ids).zip bytes),
      Arm.read_mem_bytes e.2.2 (spv s + BitVec.ofNat 64 e.1) s =
        (ρ e.2.1).setWidth (e.2.2 * 8)) :
    NativeQArgsIn sig args s :=
  nativeQArgsIn_of_call_rows hl ht hlen huses
    (nativeStackArgs_of_outgoing_reads hids hbytes hplace hfit hvals hcode hreads)

/-- The entry-state effect of a direct or indirect call preserves every argument
in a checked native signature, including full V registers and all stack bytes. -/
theorem nativeQArgsIn_call {sig : Clif.Signature} {args : List Clif.Val} {s : Arm.ArmState}
    (hsig : nativeQStackLayoutB sig = true) (h : NativeQArgsIn sig args s) (pc lr : BitVec 64) :
    NativeQArgsIn sig args (Arm.w .PC pc (Arm.w (.GPR 30#5) lr s)) := by
  obtain ⟨locs, area, hl, ht, hlen, ha⟩ := h
  obtain ⟨_, ls, bs, _, hl', _, _, _, _, hp⟩ := nativeQStackLayoutB_sound hsig
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl')
  refine ⟨locs, area, hl, ht, hlen, fun loc v hm => ?_⟩
  have hv := ha loc v hm
  cases loc with
  | stack off =>
    exact stackArgAt_of_callState hv (by simp [spv, Arm.r_of_w_different])
      (by simp [Arm.ArmState.mem_w_eq_mem]) (by simp [Arm.w_program])
  | reg r =>
    have hr := List.all_eq_true.mp hp _ (List.of_mem_zip hm).1
    cases r <;> simp [nativeQArgLocB] at hr
    case x n =>
      have hne : rnum n ≠ 30#5 := rnum_ne (by omega) (by decide) (by omega)
      simpa [regVal, Arm.r_of_w_different, hne] using hv
    case v n =>
      simpa [regVal, Arm.r_of_w_different] using hv

/-- Decoding and executing a relocated direct call preserves the checked signature. -/
theorem nativeQArgsIn_blWord {sig : Clif.Signature} {args : List Clif.Val} {s : Arm.ArmState}
    (hsig : nativeQStackLayoutB sig = true) (h : NativeQArgsIn sig args s)
    {d : Int} (hd : BinCheck.blRange d = true) :
    ∃ a, Arm.decode_raw_inst (BinCheck.blW d) = some a ∧
      NativeQArgsIn sig args (Arm.exec_inst a s) := by
  obtain ⟨hdecode, hstep⟩ := ExecWords.blW_exec hd
  exact ⟨_, hdecode, (hstep s).symm ▸ nativeQArgsIn_call hsig h _ _⟩

/-- Executing the encoded indirect call preserves the same checked signature. -/
theorem nativeQArgsIn_blr {sig : Clif.Signature} {args : List Clif.Val} {s : Arm.ArmState}
    (hsig : nativeQStackLayoutB sig = true) (h : NativeQArgsIn sig args s)
    (env : Env) {n : Nat} (hn : n ≤ 30) :
    ∃ a, (Insn.blr (.x n)).toArmInst env = .ok a ∧
      NativeQArgsIn sig args (Arm.exec_inst a s) := by
  obtain ⟨a, hdecode, hstep⟩ := encodedBlr_exec env hn
  exact ⟨a, hdecode, (hstep s).symm ▸ nativeQArgsIn_call hsig h _ _⟩

/-- The actual prologue preserves each argument of the native signature: register
arguments stay in their pins and stack arguments are read relative to entry SP. -/
theorem nativeQArgsIn_body {sig : Clif.Signature} {args : List Clif.Val}
    {af : AFunc} {entry body : Arm.ArmState} {K : Nat} (hsig : nativeQStackLayoutB sig = true)
    (h : NativeQArgsIn sig args entry) (hbody : BodyEntry af entry body)
    (hroom : StackAvail K af entry) :
    ∃ locs area, sigArgLocsWithQMem true sig = .ok (locs, area) ∧
      locs.length = args.length ∧ ∀ loc v, (loc, v) ∈ locs.zip args →
        match loc with
        | .reg r => VHolds v (regVal body r)
        | .stack off =>
          (Arm.read_mem_bytes v.ty.bytes (spv entry + BitVec.ofNat 64 off) body).setWidth v.ty.width = v.bits := by
  obtain ⟨locs, area, hl, _, hlen, ha⟩ := h
  obtain ⟨_, ls, bs, _, hl', _, _, _, _, hp⟩ := nativeQStackLayoutB_sound hsig
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl')
  refine ⟨locs, area, hl, hlen, fun loc v hm => ?_⟩
  have hv := ha loc v hm
  cases loc with
  | reg r =>
    have hr := List.all_eq_true.mp hp _ (List.of_mem_zip hm).1
    cases r <;> simp [nativeQArgLocB] at hr
    case x n =>
      change VHolds v ((xreg n body).setWidth 128)
      rw [hbody.args n hr]
      exact hv
    case v n =>
      simpa [regVal, rnum, hbody.argsV n hr] using hv
  | stack off =>
    change (Arm.read_mem_bytes v.ty.bytes (spv entry + BitVec.ofNat 64 off) body).setWidth
      v.ty.width = v.bits
    rw [stackArg_bodyBytes hbody hroom hv.fits]
    exact hv.bytes

/-- Body-entry argument contract for native instruction-selection simulation. -/
def NativeQArgsAtEntry (F : BitVec 64 → Prop) (sig : Clif.Signature)
    (args : List Clif.Val) (body : Arm.ArmState) : Prop :=
  ∃ locs area, sigArgLocsWithQMem true sig = .ok (locs, area) ∧
    args.map Clif.Val.ty = sig.params.map Clif.AbiParam.ty ∧ locs.length = args.length ∧
    ∀ loc v, (loc, v) ∈ locs.zip args → match loc with
      | .reg r => VHolds v (regVal body r)
      | .stack off =>
        let a := xreg 29 body + BitVec.ofInt 64 (16 + (off : Int))
        Avoids F v.ty.bytes a ∧ (Arm.read_mem_bytes v.ty.bytes a body).setWidth v.ty.width = v.bits

/-- The ABI and prologue establish the body contract. Incoming stack arguments
are outside a private region lying below entry SP. -/
theorem nativeQArgsAtEntry_of_body {sig : Clif.Signature} {args : List Clif.Val}
    {af : AFunc} {entry body : Arm.ArmState} {K : Nat} {F : BitVec 64 → Prop}
    (hsig : nativeQStackLayoutB sig = true) (h : NativeQArgsIn sig args entry)
    (hbody : BodyEntry af entry body) (hroom : StackAvail K af entry)
    (hframe : af.frame = true) (hF : ∀ a, F a → a.toNat < (spv entry).toNat) :
    NativeQArgsAtEntry F sig args body := by
  obtain ⟨locs, area, hl, hlen, hv⟩ := nativeQArgsIn_body hsig h hbody hroom
  obtain ⟨ls, bs, hl', hty, _, hin⟩ := h
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl')
  refine ⟨locs, area, hl, hty, hlen, fun loc v hm => ?_⟩
  cases loc with
  | reg r => exact hv _ _ hm
  | stack off =>
    have ha : xreg 29 body + BitVec.ofInt 64 (16 + (off : Int)) =
        spv entry + BitVec.ofNat 64 off := by
      rw [BitVec.ofInt_add]
      exact qStackAddr_eq _ _ off (by simpa [hframe] using hbody.fp)
    change Avoids F v.ty.bytes (xreg 29 body + BitVec.ofInt 64 (16 + (off : Int))) ∧ _
    rw [ha]
    refine ⟨?_, hv _ _ hm⟩
    have hfit := (hin _ _ hm).fits
    intro k hk hprivate
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hprivate
    have hk' : (BitVec.ofNat 64 (off + k)).toNat = off + k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hh := hF _ hprivate
    rw [BitVec.toNat_add_of_lt (by rw [hk']; omega), hk'] at hh
    omega

/-- Only actual incoming stack slots need to avoid the protected world.
This allows linked code and globals above the caller's SP. -/
theorem nativeQArgsAtEntry_of_body_avoids {sig : Clif.Signature} {args : List Clif.Val}
    {af : AFunc} {entry body : Arm.ArmState} {K : Nat} {F : BitVec 64 → Prop}
    {locs : List ArgLoc} {area : Nat}
    (hsig : nativeQStackLayoutB sig = true) (hl : sigArgLocsWithQMem true sig = .ok (locs, area))
    (h : NativeQArgsIn sig args entry) (hbody : BodyEntry af entry body)
    (hroom : StackAvail K af entry) (hframe : af.frame = true)
    (havoid : ∀ off v, (.stack off, v) ∈ locs.zip args →
      Avoids F v.ty.bytes (spv entry + BitVec.ofNat 64 off)) :
    NativeQArgsAtEntry F sig args body := by
  obtain ⟨locs', area', hloc, hlen, hv⟩ := nativeQArgsIn_body hsig h hbody hroom
  rw [hl] at hloc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hloc)
  obtain ⟨_, _, _, hty, _, _⟩ := h
  refine ⟨locs, area, hl, hty, hlen, fun loc v hm => ?_⟩
  cases loc with
  | reg r => exact hv _ _ hm
  | stack off =>
    have ha : xreg 29 body + BitVec.ofInt 64 (16 + (off : Int)) =
        spv entry + BitVec.ofNat 64 off := by
      rw [BitVec.ofInt_add]
      exact qStackAddr_eq _ _ off (by simpa [hframe] using hbody.fp)
    change Avoids F v.ty.bytes (xreg 29 body + BitVec.ofInt 64 (16 + (off : Int))) ∧ _
    rw [ha]
    exact ⟨havoid off v hm, hv _ _ hm⟩

/-- The emitted incoming Q load binds the complete source value in the VCode
register file, then continues with its remaining entry instructions. -/
theorem nativeQEntryLoad_seq {F Rd : BitVec 64 → Prop} {sig : Clif.Signature}
    {args : List Clif.Val} {body : Arm.ArmState} {locs : List ArgLoc} {area : Nat}
    (h : NativeQArgsAtEntry F sig args body)
    (hl : sigArgLocsWithQMem true sig = .ok (locs, area))
    {off : Nat} {v : Clif.Val} (hm : (.stack off, v) ∈ locs.zip args)
    (hb : v.ty.bytes = 16) (ctx : FnCtx) (base : Sem) (d : Nat) (ρ : Nat → CV)
    (hrd : ∀ k < 16, Rd (xreg 29 body + BitVec.ofInt 64 (16 + (off : Int)) + BitVec.ofNat 64 k)) :
    ∃ o body', VHolds v o ∧ SameWorld F body' body ∧ ∀ tail,
      seqRun (withQMem F Rd ctx base)
          (.load .fpuLoad128 (.vreg d .float) (.fpOffset (16 + (off : Int))) trustedFlags :: tail) ρ body =
        (seqRun (withQMem F Rd ctx base) tail (upd ρ d o) body').map SeqEnd.succ := by
  obtain ⟨ls, bs, hl', _, _, hargs⟩ := h
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl')
  have hstack := hargs _ _ hm
  change Avoids F v.ty.bytes (xreg 29 body + BitVec.ofInt 64 (16 + (off : Int))) ∧ _ at hstack
  simp only [hb] at hstack
  obtain ⟨body', hload, hworld⟩ := withQMem_load F Rd ctx base d (.fpOffset (16 + (off : Int)))
    trustedFlags [] body _ rfl hstack.1 hrd
  refine ⟨Arm.read_mem_bytes 16 (xreg 29 body + BitVec.ofInt 64 (16 + (off : Int))) body,
    body', ?_, hworld, fun tail => ?_⟩
  · have hbytes := hstack.2
    rw [hb] at hbytes
    exact hbytes
  · have hops : (MInst.load .fpuLoad128 (.vreg d .float)
        (.fpOffset (16 + (off : Int))) trustedFlags).operands =
        .ok #[⟨d, .float, .def, .late, .reg⟩] := rfl
    have hv : vuses #[(⟨d, .float, .def, .late, .reg⟩ : Operand)] ρ = [] := rfl
    simp only [seqRun, hops, hv, hload]
    simp [Operand.isDef, Operand.isEarly, Operand.isLate, vdefUpd, writeV]
    rfl

/-- Incoming Q loads can run consecutively: earlier loads do not change the
frame pointer or any byte read by a later incoming load. -/
theorem nativeQEntryLoads_run (F Rd : BitVec 64 → Prop) (ctx : FnCtx) (base : Sem)
    (rows : List (Nat × Nat × CV)) (ρ : Nat → CV) (w : Arm.ArmState)
    (hread : ∀ q ∈ rows,
      let a := xreg 29 w + BitVec.ofInt 64 (16 + (q.2.1 : Int))
      Avoids F 16 a ∧ (∀ k < 16, Rd (a + BitVec.ofNat 64 k)) ∧
        Arm.read_mem_bytes 16 a w = q.2.2) :
    ∃ w', SameWorld F w' w ∧
      seqRun (withQMem F Rd ctx base)
        (rows.map fun (d, off, _) =>
          .load .fpuLoad128 (.vreg d .float) (.fpOffset (16 + (off : Int))) trustedFlags) ρ w =
        some (.fall (rows.foldl (fun regs (d, _, v) => upd regs d v) ρ) w') := by
  induction rows generalizing ρ w with
  | nil => exact ⟨w, SameWorld.refl F w, rfl⟩
  | cons q qs ih =>
    obtain ⟨d, off, v⟩ := q
    let a := xreg 29 w + BitVec.ofInt 64 (16 + (off : Int))
    have hg := hread (d, off, v) (by simp)
    obtain ⟨w₁, hl, hw₁⟩ := withQMem_load F Rd ctx base d (.fpOffset (16 + (off : Int)))
      trustedFlags [] w a rfl hg.1 hg.2.1
    have hfp : xreg 29 w₁ = xreg 29 w := hw₁.1 (.GPR 29#5) (by simp [Masked])
    have htailRead : ∀ q ∈ qs,
        let a := xreg 29 w₁ + BitVec.ofInt 64 (16 + (q.2.1 : Int))
        Avoids F 16 a ∧ (∀ k < 16, Rd (a + BitVec.ofNat 64 k)) ∧
          Arm.read_mem_bytes 16 a w₁ = q.2.2 := by
      intro q hq
      dsimp only
      rw [hfp]
      obtain ⟨hav, hrd, hv⟩ := hread q (List.mem_cons_of_mem _ hq)
      exact ⟨hav, hrd, (read_mem_bytes_sameWorld hw₁ hav).trans hv⟩
    obtain ⟨w₂, hw₂, htail⟩ := ih (upd ρ d v) w₁ htailRead
    refine ⟨w₂, hw₂.trans hw₁, ?_⟩
    have hops : (MInst.load .fpuLoad128 (.vreg d .float)
        (.fpOffset (16 + (off : Int))) trustedFlags).operands =
        .ok #[⟨d, .float, .def, .late, .reg⟩] := rfl
    have hu : vuses #[(⟨d, .float, .def, .late, .reg⟩ : Operand)] ρ = [] := rfl
    have hv : Arm.read_mem_bytes 16 a w = v := hg.2.2
    rw [hv] at hl
    simp only [List.map_cons, List.foldl_cons, seqRun, hops, hu, hl]
    simp [Operand.isDef, Operand.isEarly, Operand.isLate, vdefUpd, writeV, htail, SeqEnd.succ]

/-- Scalar stack arguments in a native function use the original typed load
and bind the same VCode value, with the Q guard active for the continuation. -/
theorem nativeScalarEntryLoad_seq {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefines F ctx.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F ctx.slotBase base)
    (d off n : Nat) (c : RegClass) (ρ : Nat → CV) (w : Arm.ArmState)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (hc : c = .float → n = 4 ∨ n = 8)
    (hav : Avoids F n (xreg 29 w + BitVec.ofInt 64 (16 + (off : Int)))) :
    ∃ w', SameWorld F w' w ∧ ∀ tail,
      seqRun (withQMem F Rd ctx base)
        (stackArgLoad (.vreg d c) n (.fpOffset (16 + (off : Int))) :: tail) ρ w =
      (seqRun (withQMem F Rd ctx base) tail
        (upd ρ d (match c with
          | .int => ofX (loadVal (loadOpOfBytes n) (xreg 29 w + BitVec.ofInt 64 (16 + (off : Int))) w)
          | .float => (Arm.read_mem_bytes n (xreg 29 w + BitVec.ofInt 64 (16 + (off : Int))) w).setWidth 128)) w').map
        SeqEnd.succ := by
  let a := xreg 29 w + BitVec.ofInt 64 (16 + (off : Int))
  cases c with
  | int =>
    have hb : (loadOpOfBytes n).bytes = n := by rcases hn with rfl | rfl | rfl | rfl <;> rfl
    have hop : loadOpOfBytes n ≠ .fpuLoad128 := by rcases hn with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨w', hs, hw⟩ := hM.1 (loadOpOfBytes n) d (.fpOffset (16 + (off : Int)))
      trustedFlags [] w a hop rfl (by rw [hb]; exact hav)
    refine ⟨w', hw, fun tail => ?_⟩
    have hsem := hs
    rw [← withQMem_intLoad (F := F) (Rd := Rd) (ctx := ctx) (base := base)
      (loadOpOfBytes n) d (.fpOffset (16 + (off : Int))) trustedFlags [] w] at hsem
    have hops : (MInst.load (loadOpOfBytes n) (.vreg d .int)
        (.fpOffset (16 + (off : Int))) trustedFlags).operands =
        .ok #[⟨d, .int, .def, .late, .reg⟩] := rfl
    have hu : vuses #[(⟨d, .int, .def, .late, .reg⟩ : Operand)] ρ = [] := rfl
    simp only [stackArgLoad, Reg.homeCls, seqRun, hops, hu, hsem]
    simp [Operand.isDef, Operand.isEarly, Operand.isLate, vdefUpd, writeV, a]
  | float =>
    have h48 := hc rfl
    let sz : ScalarSize := if n == 4 then .size32 else .size64
    have hsz : sz = .size32 ∨ sz = .size64 := by simp only [sz]; split <;> simp
    have hb : sz.bytes = n := by rcases h48 with rfl | rfl <;> rfl
    obtain ⟨w', hs, hw⟩ := hFP.1 sz d (.fpOffset (16 + (off : Int)))
      trustedFlags [] w a hsz rfl (by rw [hb]; exact hav) (fun _ _ => trivial)
    refine ⟨w', hw, fun tail => ?_⟩
    have hsem := hs
    rw [← withQMem_scalarLoad (F := F) (Rd := Rd) (ctx := ctx) (base := base)
      sz d (.fpOffset (16 + (off : Int))) trustedFlags [] w, hb] at hsem
    have hops : (MInst.fpuLoad sz (.vreg d .float)
        (.fpOffset (16 + (off : Int))) trustedFlags).operands =
        .ok #[⟨d, .float, .def, .late, .reg⟩] := rfl
    have hu : vuses #[(⟨d, .float, .def, .late, .reg⟩ : Operand)] ρ = [] := rfl
    change seqRun (withQMem F Rd ctx base)
        (.fpuLoad sz (.vreg d .float) (.fpOffset (16 + (off : Int))) trustedFlags :: tail) ρ w = _
    simp only [seqRun, hops, hu, hsem]
    simp [Operand.isDef, Operand.isEarly, Operand.isLate, vdefUpd, writeV, a]

/-- One stack placement in the native entry schedule. -/
structure NativeStackArg where
  dst : Nat
  cls : RegClass
  off : Nat
  bytes : Nat

def NativeStackArg.addr (q : NativeStackArg) (w : Arm.ArmState) : BitVec 64 :=
  xreg 29 w + BitVec.ofInt 64 (16 + (q.off : Int))

def NativeStackArg.inst (q : NativeStackArg) : MInst :=
  let am := AMode.fpOffset (16 + (q.off : Int))
  if q.bytes == 16 then .load .fpuLoad128 (.vreg q.dst q.cls) am trustedFlags
  else stackArgLoad (.vreg q.dst q.cls) q.bytes am

def NativeStackArg.payload (q : NativeStackArg) (w : Arm.ArmState) : CV :=
  match q.cls with
  | .int => ofX (loadVal (loadOpOfBytes q.bytes) (q.addr w) w)
  | .float => (Arm.read_mem_bytes q.bytes (q.addr w) w).setWidth 128

def NativeStackArg.WidthOk (q : NativeStackArg) : Prop :=
  (q.cls = .float ∧ q.bytes = 16) ∨
  ((q.bytes = 1 ∨ q.bytes = 2 ∨ q.bytes = 4 ∨ q.bytes = 8) ∧
    (q.cls = .float → q.bytes = 4 ∨ q.bytes = 8))

private theorem nativeStackArg_payload_world {F : BitVec 64 → Prop} {s t : Arm.ArmState}
    (q : NativeStackArg) (hw : SameWorld F s t) (hok : q.WidthOk) (hav : Avoids F q.bytes (q.addr t)) :
    q.payload s = q.payload t := by
  have hf : xreg 29 s = xreg 29 t := hw.1 (.GPR 29#5) (by simp [Masked])
  have ha : q.addr s = q.addr t := by simp [NativeStackArg.addr, hf]
  cases hc : q.cls with
  | int =>
    have hn : q.bytes = 1 ∨ q.bytes = 2 ∨ q.bytes = 4 ∨ q.bytes = 8 := by
      rcases hok with ⟨hc', _⟩ | hs
      · simp [hc] at hc'
      · exact hs.1
    have hb : (loadOpOfBytes q.bytes).bytes = q.bytes := by
      rcases hn with h | h | h | h <;> rw [h] <;> rfl
    simp only [NativeStackArg.payload, hc, ha]
    have hr := read_mem_bytes_sameWorld hw hav
    rw [← hb] at hr
    simp only [loadVal, hr]
  | float =>
    simp only [NativeStackArg.payload, hc, ha, read_mem_bytes_sameWorld hw hav]

private theorem nativeStackArg_step {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefines F ctx.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F ctx.slotBase base)
    (q : NativeStackArg) (ρ : Nat → CV) (w : Arm.ArmState)
    (hok : q.WidthOk) (hav : Avoids F q.bytes (q.addr w))
    (hrd : q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k)) :
    ∃ w', SameWorld F w' w ∧ ∀ tail,
      seqRun (withQMem F Rd ctx base) (q.inst :: tail) ρ w =
        (seqRun (withQMem F Rd ctx base) tail (upd ρ q.dst (q.payload w)) w').map SeqEnd.succ := by
  obtain ⟨d, c, off, n⟩ := q
  rcases hok with ⟨hc, hn⟩ | ⟨hn, hc⟩
  · change c = .float at hc
    change n = 16 at hn
    subst c
    subst n
    obtain ⟨w', hl, hw⟩ := withQMem_load F Rd ctx base d (.fpOffset (16 + (off : Int)))
      trustedFlags [] w _ rfl hav (hrd rfl)
    refine ⟨w', hw, fun tail => ?_⟩
    have hops : (MInst.load .fpuLoad128 (.vreg d .float)
        (.fpOffset (16 + (off : Int))) trustedFlags).operands =
        .ok #[⟨d, .float, .def, .late, .reg⟩] := rfl
    have hu : vuses #[(⟨d, .float, .def, .late, .reg⟩ : Operand)] ρ = [] := rfl
    change seqRun (withQMem F Rd ctx base)
        (.load .fpuLoad128 (.vreg d .float) (.fpOffset (16 + (off : Int))) trustedFlags :: tail) ρ w = _
    simp only [seqRun, hops, hu, hl]
    simp [Operand.isDef, Operand.isEarly, Operand.isLate, vdefUpd, writeV,
      NativeStackArg.payload, NativeStackArg.addr, xreg]
  · have h16 : n ≠ 16 := by
      change n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 at hn
      omega
    cases c <;>
      simpa [NativeStackArg.inst, NativeStackArg.addr, NativeStackArg.payload, h16] using
        (nativeScalarEntryLoad_seq (Rd := Rd) hM hFP d off n _ ρ w hn hc hav)

/-- Run a list of mixed scalar and Q stack loads in its emitted order. The
register updates use the payloads at body entry, not a later world. -/
theorem nativeStackArgs_run {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefines F ctx.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F ctx.slotBase base)
    (rows : List (NativeStackArg × CV)) (ρ : Nat → CV) (w : Arm.ArmState)
    (h : ∀ p ∈ rows, p.1.WidthOk ∧ Avoids F p.1.bytes (p.1.addr w) ∧
      (p.1.bytes = 16 → ∀ k < 16, Rd (p.1.addr w + BitVec.ofNat 64 k)) ∧ p.1.payload w = p.2) :
    ∃ w', SameWorld F w' w ∧
      seqRun (withQMem F Rd ctx base) (rows.map (·.1.inst)) ρ w =
        some (.fall (rows.foldl (fun regs (q, v) => upd regs q.dst v) ρ) w') := by
  induction rows generalizing ρ w with
  | nil => exact ⟨w, SameWorld.refl F w, rfl⟩
  | cons pair rest ih =>
    obtain ⟨q, v⟩ := pair
    obtain ⟨hok, hav, hrd, hv⟩ := h (q, v) (by simp)
    obtain ⟨w₁, hw₁, hr₁⟩ := nativeStackArg_step hM hFP q ρ w hok hav hrd
    have hf : xreg 29 w₁ = xreg 29 w := hw₁.1 (.GPR 29#5) (by simp [Masked])
    obtain ⟨w₂, hw₂, hr₂⟩ := ih (upd ρ q.dst v) w₁ (by
      intro pair hm
      obtain ⟨p, u⟩ := pair
      obtain ⟨hp, ha, hr, hu⟩ := h (p, u) (List.mem_cons_of_mem _ hm)
      have he : p.addr w₁ = p.addr w := by simp [NativeStackArg.addr, hf]
      exact ⟨hp, he ▸ ha, he ▸ hr, (nativeStackArg_payload_world p hw₁ hp ha).trans hu⟩)
    refine ⟨w₂, hw₂.trans hw₁, ?_⟩
    simp only [List.map_cons, List.foldl_cons, hr₁, hv, hr₂, Option.map_some, SeqEnd.succ]

/-- A checked stack placement reads a payload that holds the source argument,
including the upper half of a Q argument. -/
theorem nativeStackArg_holds {F : BitVec 64 → Prop} {sig : Clif.Signature}
    {args : List Clif.Val} {w : Arm.ArmState} {locs : List ArgLoc} {area : Nat}
    (h : NativeQArgsAtEntry F sig args w)
    (hl : sigArgLocsWithQMem true sig = .ok (locs, area))
    (q : NativeStackArg) (v : Clif.Val) (hm : (.stack q.off, v) ∈ locs.zip args)
    (hb : q.bytes = v.ty.bytes) (hok : q.WidthOk) :
    Avoids F q.bytes (q.addr w) ∧ VHolds v (q.payload w) := by
  obtain ⟨ls, a, hl', _, _, ha⟩ := h
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl')
  have hv := ha _ _ hm
  change Avoids F v.ty.bytes (q.addr w) ∧
    (Arm.read_mem_bytes v.ty.bytes (q.addr w) w).setWidth v.ty.width = v.bits at hv
  rw [← hb] at hv
  refine ⟨hv.1, ?_⟩
  have hwidth : v.ty.width ≤ q.bytes * 8 := by
    rw [hb]
    cases v.ty <;> decide
  cases hc : q.cls with
  | float =>
    have hn : q.bytes ≤ 16 := by
      rcases hok with ⟨_, he⟩ | ⟨_, hs⟩
      · omega
      · have := hs hc
        omega
    simpa only [VHolds, NativeStackArg.payload, hc,
      BitVec.setWidth_setWidth_of_le _ (show v.ty.width ≤ 128 by omega)] using hv.2
  | int =>
    have hn : q.bytes = 1 ∨ q.bytes = 2 ∨ q.bytes = 4 ∨ q.bytes = 8 := by
      rcases hok with ⟨he, _⟩ | hs
      · simp [hc] at he
      · exact hs.1
    have hw : v.ty.width ≤ 64 := by omega
    have he : (loadOpOfBytes q.bytes).bytes = q.bytes ∧ loadSigned (loadOpOfBytes q.bytes) = false := by
      rcases hn with ht | ht | ht | ht <;> rw [ht] <;> decide
    have hread := hv.2
    rw [← he.1] at hread
    simpa only [VHolds, NativeStackArg.payload, hc, ofX, loadVal, he.2,
      Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_setWidth_of_le _ (show v.ty.width ≤ 128 by omega),
      BitVec.setWidth_setWidth_of_le _ hw] using hread

/-- Source-indexed stack rows. Destinations are the checked parameter virtual
register identifiers, in parameter order. -/
def nativeStackSchedule (dests : List Nat) (locs : List ArgLoc) (args : List Clif.Val) :
    List (NativeStackArg × Clif.Val) :=
  (dests.zip (locs.zip args)).filterMap fun (d, loc, v) =>
    match loc with
    | .reg _ => none
    | .stack off => some (⟨d, tyClass v.ty, off, v.ty.bytes⟩, v)

private theorem nativeStackSchedule_row {dests : List Nat} {locs : List ArgLoc}
    {args : List Clif.Val} {q : NativeStackArg} {v : Clif.Val}
    (h : (q, v) ∈ nativeStackSchedule dests locs args) :
    (.stack q.off, v) ∈ locs.zip args ∧ q.cls = tyClass v.ty ∧ q.bytes = v.ty.bytes := by
  obtain ⟨⟨d, loc, v'⟩, hm, he⟩ := List.mem_filterMap.mp h
  have hr := (List.of_mem_zip hm).2
  cases loc <;> simp at he
  case stack off =>
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hr, rfl, rfl⟩

/-- Lift caller-side stack separation to the exact scheduled loads. -/
theorem nativeStackSchedule_caller_avoids {dests : List Nat} {locs : List ArgLoc}
    {args : List Clif.Val} {af : AFunc} {entry body : Arm.ArmState} {F : BitVec 64 → Prop}
    (hbody : BodyEntry af entry body) (hframe : af.frame = true)
    (havoid : ∀ off v, (.stack off, v) ∈ locs.zip args →
      Avoids F v.ty.bytes (spv entry + BitVec.ofNat 64 off))
    {q : NativeStackArg} {v : Clif.Val} (hq : (q, v) ∈ nativeStackSchedule dests locs args) :
    Avoids F q.bytes (q.addr body) := by
  obtain ⟨hmem, _, hbytes⟩ := nativeStackSchedule_row hq
  have ha : q.addr body = spv entry + BitVec.ofNat 64 q.off := by
    unfold NativeStackArg.addr
    rw [BitVec.ofInt_add]
    exact qStackAddr_eq _ _ _ (by simpa [hframe] using hbody.fp)
  rw [hbytes, ha]
  exact havoid q.off v hmem

/-- With one destination per source argument, the layout-derived schedule
includes every stack-passed argument; neither zip can truncate a stack row. -/
theorem nativeStackSchedule_complete {dests : List Nat} {locs : List ArgLoc}
    {args : List Clif.Val} {off : Nat} {v : Clif.Val}
    (hlen : dests.length = args.length) (hv : (ArgLoc.stack off, v) ∈ locs.zip args) :
    ∃ (i d : Nat), dests[i]? = some d ∧ locs[i]? = some (ArgLoc.stack off) ∧ args[i]? = some v ∧
      (⟨d, tyClass v.ty, off, v.ty.bytes⟩, v) ∈ nativeStackSchedule dests locs args := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨hl, ha⟩ := List.getElem?_zip_eq_some.mp hi
  have hd : i < dests.length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp ha).1
  let d := dests[i]'hd
  have he : dests[i]? = some d := List.getElem?_eq_getElem hd
  refine ⟨i, d, he, hl, ha, List.mem_filterMap.mpr ⟨(d, .stack off, v), ?_, rfl⟩⟩
  exact List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨he, hi⟩⟩

/-- The stack schedule derived from ABI locations reads the source payloads
and executes under the scalar and Q load contracts. -/
theorem nativeStackSchedule_run {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefines F ctx.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F ctx.slotBase base)
    {sig : Clif.Signature} {args : List Clif.Val} {locs : List ArgLoc} {area : Nat}
    (dests : List Nat) (ρ : Nat → CV) (w : Arm.ArmState)
    (h : NativeQArgsAtEntry F sig args w)
    (hl : sigArgLocsWithQMem true sig = .ok (locs, area))
    (ht : ∀ v ∈ args, nativeQValTyOk v.ty = true)
    (hr : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k)) :
    let rows := nativeStackSchedule dests locs args
    ∃ w', SameWorld F w' w ∧
      (∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ rows → VHolds v (q.payload w)) ∧
      seqRun (withQMem F Rd ctx base) (rows.map (·.1.inst)) ρ w =
        some (.fall (rows.foldl (fun regs (q, _) => upd regs q.dst (q.payload w)) ρ) w') := by
  let rows := nativeStackSchedule dests locs args
  have hrow : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ rows →
      q.WidthOk ∧ Avoids F q.bytes (q.addr w) ∧ VHolds v (q.payload w) := by
    intro q v hm
    obtain ⟨hv, hc, hb⟩ := nativeStackSchedule_row hm
    have hty := ht v (List.of_mem_zip hv).2
    have hw : q.WidthOk := by
      rw [NativeStackArg.WidthOk, hc, hb]
      cases ht' : v.ty <;> first | exact False.elim (by rw [ht'] at hty; contradiction) | decide
    exact ⟨hw, nativeStackArg_holds h hl q v hv hb hw⟩
  obtain ⟨w', hw', hs⟩ := nativeStackArgs_run (Rd := Rd) hM hFP
    (rows.map fun p => (p.1, p.1.payload w)) ρ w (by
      intro p hp
      obtain ⟨⟨q, v⟩, hm, rfl⟩ := List.mem_map.mp hp
      obtain ⟨ho, ha, _⟩ := hrow q v hm
      exact ⟨ho, ha, hr q v hm, rfl⟩)
  exact ⟨w', hw', fun q v hm => (hrow q v hm).2.2, by
    simpa only [List.map_map, List.foldl_map, Function.comp_def] using hs⟩

/-- Native argument copies retain the base driver's full-width physical
register reads. Fixed late definitions need no virtual input values. -/
theorem nativeArgs_seed {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (hd : Driver.DriverSem base) (pins : List (Reg × Reg)) (ops : Array Operand)
    (hop : (MInst.args pins).operands = .ok ops)
    (hdefs : ∀ o ∈ ops.toList, o.kind = .def)
    (hlen : ops.size = pins.length)
    (ρ : Nat → CV) (w : Arm.ArmState) :
    seqRun (withQMem F Rd ctx base) [.args pins] ρ w =
      some (.fall (vdefUpd ops (pins.map fun p => regVal w p.2) ρ) w) := by
  have hu : vuses ops ρ = [] := by
    simp only [vuses, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro o ho
    simp [Operand.isUse, hdefs o ho]
  have hlen' : (pins.map fun p => regVal w p.2).length =
      (ops.toList.filter Operand.isDef).length := by
    rw [List.filter_eq_self.mpr (fun o ho => by simp [Operand.isDef, hdefs o ho])]
    simpa using hlen.symm
  have hs : withQMem F Rd ctx base (.args pins) [] w =
      some (pins.map (fun p => regVal w p.2), w, .next) := hd.args pins w
  simp only [seqRun, hop, hu, hs, hlen', ite_true, Option.map_some, SeqEnd.succ]

/-- Check the actual operand receipt for register argument initialization. -/
def nativeArgsSeedB (pins : List (Reg × Reg)) : Bool :=
  match (MInst.args pins).operands with
  | .ok ops => ops.size == pins.length && ops.all (fun o => decide (o.kind = .def))
  | .error _ => false

theorem nativeArgs_seed_checked {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (hd : Driver.DriverSem base) (pins : List (Reg × Reg)) (h : nativeArgsSeedB pins = true)
    (ρ : Nat → CV) (w : Arm.ArmState) :
    ∃ ops, (MInst.args pins).operands = .ok ops ∧
      seqRun (withQMem F Rd ctx base) [.args pins] ρ w =
        some (.fall (vdefUpd ops (pins.map fun p => regVal w p.2) ρ) w) := by
  unfold nativeArgsSeedB at h
  split at h
  · rename_i ops hop
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨ops, hop, nativeArgs_seed hd pins ops hop ?_ h.1 ρ w⟩
    intro o ho
    have hm : o ∈ ops := by simpa using ho
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm
    exact of_decide_eq_true (Array.all_eq_true.mp h.2 i hi)
  · cases h

/-- Compute the entry stack code from types alone, before any argument values
exist. The verifier does not need to inspect run-time values to check the prefix. -/
def nativeStackCode (dests : List Nat) (locs : List ArgLoc) (tys : List Clif.Ty) : List MInst :=
  (dests.zip (locs.zip tys)).filterMap fun (d, loc, ty) =>
    match loc with
    | .reg _ => none
    | .stack off => some (NativeStackArg.inst ⟨d, tyClass ty, off, ty.bytes⟩)

theorem nativeStackSchedule_code (dests : List Nat) (locs : List ArgLoc) (args : List Clif.Val) :
    (nativeStackSchedule dests locs args).map (·.1.inst) =
      nativeStackCode dests locs (args.map Clif.Val.ty) := by
  induction dests generalizing locs args with
  | nil => rfl
  | cons d dests ih =>
    cases locs with
    | nil => rfl
    | cons loc locs =>
      cases args with
      | nil => rfl
      | cons v args =>
        have h := ih locs args
        cases loc <;>
          simp [nativeStackSchedule, nativeStackCode] at h ⊢ <;> rw [h]

deriving instance DecidableEq for ArgLoc

/-- Register pins in parameter order, with the same destinations as stack rows. -/
def nativeRegisterPins (dests : List Nat) (locs : List ArgLoc) (tys : List Clif.Ty) :
    List (Reg × Reg) :=
  (dests.zip (locs.zip tys)).filterMap fun (d, loc, ty) =>
    match loc with
    | .reg p => some (.vreg d (tyClass ty), p)
    | .stack _ => none

/-- The static entry obligations consumed by `nativeEntrySchedule_steps`.
All checks use the actual signature and emitted VCode, not argument values. -/
def nativeEntryStaticB (f : Clif.Function) (ctx : Ctx) (rename : Reg → Reg) (vc : VCode)
    (locs : List ArgLoc) (area : Nat) (dests : List Nat) (pins : List (Reg × Reg)) : Bool :=
  let tys := f.sig.params.map Clif.AbiParam.ty
  let loads := nativeStackCode dests locs tys
  decide (sigArgLocsWithQMem true f.sig = .ok (locs, area)) &&
    (dests.length == tys.length) && decide dests.Nodup &&
    decide (f.blocks.head?.map (fun b => b.params.map Prod.fst) = some dests) &&
    decide (pins = nativeRegisterPins dests locs tys) &&
    tys.all nativeQValTyOk && nativeArgsSeedB pins &&
    nativeQEntryCheck f ctx rename vc &&
    decide (nativeQEntryPrefix f ctx rename = .ok (.args pins :: loads)) &&
    decide (1 + loads.length < (vc.blocks[0]?.map (·.insts.size)).getD 0)

theorem nativeEntryStaticB_sound {f : Clif.Function} {ctx : Ctx} {rename : Reg → Reg}
    {vc : VCode} {locs : List ArgLoc} {area : Nat} {dests : List Nat} {pins : List (Reg × Reg)}
    (h : nativeEntryStaticB f ctx rename vc locs area dests pins = true) :
    sigArgLocsWithQMem true f.sig = .ok (locs, area) ∧
      dests.length = f.sig.params.length ∧ dests.Nodup ∧
      f.blocks.head?.map (fun b => b.params.map Prod.fst) = some dests ∧
      pins = nativeRegisterPins dests locs (f.sig.params.map Clif.AbiParam.ty) ∧
      (f.sig.params.map Clif.AbiParam.ty).all nativeQValTyOk = true ∧
      nativeArgsSeedB pins = true ∧ nativeQEntryCheck f ctx rename vc = true ∧
      nativeQEntryPrefix f ctx rename =
        .ok (.args pins :: nativeStackCode dests locs (f.sig.params.map Clif.AbiParam.ty)) ∧
      1 + (nativeStackCode dests locs (f.sig.params.map Clif.AbiParam.ty)).length <
        (vc.blocks[0]?.map (·.insts.size)).getD 0 := by
  simp only [nativeEntryStaticB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_map] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hn⟩, hd⟩, hentry⟩, hpins⟩, ht⟩, hs⟩, hc⟩, hp⟩, hb⟩ := h
  exact ⟨hl, hn, hd, hentry, hpins, ht, hs, hc, hp, hb⟩

/-- Combine ABI register seeding and mixed stack loads on the actual checked
VCode entry prefix, not on a separate instruction list. -/
theorem nativeEntrySchedule_steps {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefines F ctx.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F ctx.slotBase base)
    {f : Clif.Function} {lctx : Ctx} {rename : Reg → Reg} {vc : VCode}
    {args : List Clif.Val} {locs : List ArgLoc} {area : Nat}
    (dests : List Nat) (pins : List (Reg × Reg)) (ρ : Nat → CV) (w : Arm.ArmState)
    (h : NativeQArgsAtEntry F f.sig args w)
    (hr : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hd : Driver.DriverSem base)
    (hcheck : nativeEntryStaticB f lctx rename vc locs area dests pins = true) :
    let rows := nativeStackSchedule dests locs args
    ∃ ops w', (MInst.args pins).operands = .ok ops ∧ SameWorld F w' w ∧
      Star (VStep vc (withQMem F Rd ctx base)) (.run ⟨0, 0, ρ, w⟩)
        (.run ⟨0, 1 + rows.length, rows.foldl (fun file (q, _) => upd file q.dst (q.payload w))
          (vdefUpd ops (pins.map fun p => regVal w p.2) ρ), w'⟩) := by
  obtain ⟨hl, _, _, _, _, htys, hseed, hprefix, hp, hbody⟩ := nativeEntryStaticB_sound hcheck
  have h' := h
  obtain ⟨_, _, _, hty, _, _⟩ := h'
  have ht : ∀ v ∈ args, nativeQValTyOk v.ty = true := by
    intro v hv
    apply List.all_eq_true.mp htys
    rw [← hty]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  have hcode : (nativeStackSchedule dests locs args).map (·.1.inst) =
      nativeStackCode dests locs (f.sig.params.map Clif.AbiParam.ty) := by
    rw [nativeStackSchedule_code, hty]
  rw [← hcode] at hp hbody
  simp only [List.length_map] at hbody
  obtain ⟨ops, hop, hreg⟩ := nativeArgs_seed_checked (F := F) (Rd := Rd) (ctx := ctx) hd pins hseed ρ w
  obtain ⟨w', hw, _, hstack⟩ := nativeStackSchedule_run (Rd := Rd) hM hFP dests _ w h hl ht hr
  have hrun := seqRun_append_fall' _ hreg hstack
  exact ⟨ops, w', hop, hw, by
    simpa [Nat.add_comm] using
      nativeQEntryCheck_steps hprefix hp (by simpa [Nat.add_comm] using hbody) hrun⟩

/-- Later stack loads cannot overwrite an earlier argument when the scheduled
virtual destinations are distinct. -/
theorem nativeStackSchedule_get_payload (rows : List (NativeStackArg × Clif.Val))
    (w : Arm.ArmState) (ρ : Nat → CV) (hn : (rows.map (·.1.dst)).Nodup)
    {q : NativeStackArg} {v : Clif.Val} (hq : (q, v) ∈ rows) :
    (rows.foldl (fun file (p, _) => upd file p.dst (p.payload w)) ρ) q.dst = q.payload w := by
  have preserves : ∀ (xs : List (NativeStackArg × Clif.Val)) (regs : Nat → CV),
      q.dst ∉ xs.map (·.1.dst) →
      (xs.foldl (fun file (p, _) => upd file p.dst (p.payload w)) regs) q.dst = regs q.dst := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons p xs ih =>
      intro regs h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.foldl_cons, ih _ h.2]
      simp [upd, h.1]
  induction rows generalizing ρ with
  | nil => cases hq
  | cons p rows ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hq with rfl | htail
    · rw [preserves _ _ hn.1]
      simp [upd]
    · exact ih _ hn.2 htail

/-- Distinct source parameters cannot alias two stack argument destinations. -/
theorem nativeStackSchedule_nodup {dests : List Nat} {locs : List ArgLoc}
    {args : List Clif.Val} (hd : dests.Nodup) :
    ((nativeStackSchedule dests locs args).map (·.1.dst)).Nodup := by
  induction dests generalizing locs args with
  | nil => simp [nativeStackSchedule]
  | cons d ds ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    cases locs with
    | nil => simp [nativeStackSchedule]
    | cons loc ls =>
      cases args with
      | nil => simp [nativeStackSchedule]
      | cons v vs =>
        cases loc with
        | reg r => simpa [nativeStackSchedule] using ih (locs := ls) (args := vs) hd
        | stack off =>
          change (d :: (nativeStackSchedule ds ls vs).map (·.1.dst)).Nodup
          refine List.nodup_cons.mpr ⟨?_, ih hd⟩
          intro hm
          obtain ⟨⟨q, a⟩, hq, he⟩ := List.mem_map.mp hm
          obtain ⟨⟨dst, loc, arg⟩, hzip, hout⟩ := List.mem_filterMap.mp hq
          cases loc with
          | reg r => cases hout
          | stack off' =>
            cases hout
            exact hn (he ▸ (List.of_mem_zip hzip).1)

/-- The final stack-entry register file holds each source stack argument,
independently of the register file before the stack loads. -/
theorem nativeEntryStack_held {F : BitVec 64 → Prop} {f : Clif.Function}
    {lctx : Ctx} {rename : Reg → Reg} {vc : VCode} {locs : List ArgLoc} {area : Nat}
    {dests : List Nat} {pins : List (Reg × Reg)} {args : List Clif.Val}
    {w : Arm.ArmState} {ρ : Nat → CV}
    (h : NativeQArgsAtEntry F f.sig args w)
    (hc : nativeEntryStaticB f lctx rename vc locs area dests pins = true)
    {q : NativeStackArg} {v : Clif.Val} (hq : (q, v) ∈ nativeStackSchedule dests locs args) :
    VHolds v ((nativeStackSchedule dests locs args).foldl
      (fun file (p, _) => upd file p.dst (p.payload w)) ρ q.dst) := by
  obtain ⟨hl, _, hnd, _, _, htys, _, _, _, _⟩ := nativeEntryStaticB_sound hc
  obtain ⟨hv, hclass, hbytes⟩ := nativeStackSchedule_row hq
  have ha := (List.of_mem_zip hv).2
  have ht : nativeQValTyOk v.ty = true := by
    apply List.all_eq_true.mp htys
    obtain ⟨_, _, _, hty, _, _⟩ := h
    rw [← hty]
    exact List.mem_map.mpr ⟨v, ha, rfl⟩
  have hw : q.WidthOk := by
    rw [NativeStackArg.WidthOk, hclass, hbytes]
    cases ht' : v.ty <;> first | exact False.elim (by rw [ht'] at ht; contradiction) | decide
  rw [nativeStackSchedule_get_payload _ _ _ (nativeStackSchedule_nodup hnd) hq]
  exact (nativeStackArg_holds h hl q v hv hbytes hw).2

/-- The stack part of entry leaves a register-passed parameter's virtual
destination unchanged. The two schedules partition the same parameter list. -/
theorem nativeEntryStack_preserves_pin {dests : List Nat} {locs : List ArgLoc}
    {args : List Clif.Val} (hn : dests.Nodup) {d : Nat} {c : RegClass} {r : Reg}
    (hp : (.vreg d c, r) ∈ nativeRegisterPins dests locs (args.map Clif.Val.ty))
    (ρ : Nat → CV) (w : Arm.ArmState) :
    (nativeStackSchedule dests locs args).foldl
      (fun file (q, _) => upd file q.dst (q.payload w)) ρ d = ρ d := by
  have onlyDests {ds : List Nat} {ls : List ArgLoc} {vs : List Clif.Val} :
      ∀ (file : Nat → CV), d ∉ ds →
        (nativeStackSchedule ds ls vs).foldl
          (fun f (q, _) => upd f q.dst (q.payload w)) file d = file d := by
    induction ds generalizing ls vs with
    | nil => intro _ _; rfl
    | cons j js ih =>
      intro file h
      obtain ⟨hneq, htail⟩ := not_or.mp (fun hm => h (List.mem_cons.mpr hm))
      cases ls with
      | nil => rfl
      | cons l ls =>
        cases vs with
        | nil => rfl
        | cons v vs =>
          cases l with
          | reg p => exact ih file htail
          | stack off =>
            change (nativeStackSchedule js ls vs).foldl _ (upd file j _) d = file d
            rw [ih _ htail]
            simp [upd, hneq]
  induction dests generalizing locs args ρ with
  | nil => cases hp
  | cons j js ih =>
    obtain ⟨hj, htail⟩ := List.nodup_cons.mp hn
    cases locs with
    | nil => cases hp
    | cons l ls =>
      cases args with
      | nil => cases hp
      | cons v vs =>
        cases l with
        | reg p =>
          change (.vreg d c, r) ∈ (.vreg j (tyClass v.ty), p) ::
            nativeRegisterPins js ls (vs.map Clif.Val.ty) at hp
          rcases List.mem_cons.mp hp with he | hp
          · cases he
            exact onlyDests (ds := js) (ls := ls) (vs := vs) ρ hj
          · exact ih htail hp ρ
        | stack off =>
          change (.vreg d c, r) ∈ nativeRegisterPins js ls (vs.map Clif.Val.ty) at hp
          have hd : d ∈ js := by
            obtain ⟨⟨k, l, t⟩, hz, he⟩ := List.mem_filterMap.mp hp
            cases l with
            | stack _ => cases he
            | reg _ =>
              cases he
              exact (List.of_mem_zip hz).1
          change (nativeStackSchedule js ls vs).foldl _ (upd ρ j _) d = ρ d
          rw [ih htail hp]
          simp [upd, show d ≠ j from fun he => hj (he ▸ hd)]

/-- Actual fixed-def operands seed the entire physical register value for
each distinct entry pin, independent of the pin's register class. -/
theorem nativeArgsLookup {ns : List (Nat × RegClass × Reg)} {ops : Array Operand}
    (hop : (MInst.args (argPairsC ns)).operands = .ok ops)
    (hn : (ns.map (·.1)).Nodup) {q : Nat × RegClass × Reg} (hq : q ∈ ns)
    (ρ : Nat → CV) (w : Arm.ArmState) :
    vdefUpd ops ((argPairsC ns).map fun p => regVal w p.2) ρ q.1 = regVal w q.2.2 := by
  rw [operands_argsC] at hop
  cases hop
  let outs := ns.map (fun p => regVal w p.2.2)
  have hdef : (argOpsC ns).filter Operand.isDef = argOpsC ns := by
    apply List.filter_eq_self.mpr
    intro o ho
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ho
    rfl
  have hearly : ((argOpsC ns).zip outs).filter (·.1.isEarly) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    rw [← hj]
    simp [Operand.isEarly]
  have hlate : ((argOpsC ns).zip outs).filter (·.1.isLate) = (argOpsC ns).zip outs := by
    apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    rw [← hj]
    rfl
  simp only [argPairsC, List.map_map, Function.comp_def]
  change vdefUpd (argOpsC ns).toArray outs ρ q.1 = _
  simp only [vdefUpd, List.toList_toArray, hdef, hearly, hlate]
  change writeV ρ ((argOpsC ns).zip outs) q.1 = _
  dsimp only [outs]
  clear hdef hearly hlate outs
  induction ns generalizing ρ with
  | nil => cases hq
  | cons j ns ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hq with rfl | hq
    · change writeV (upd ρ q.1 (regVal w q.2.2))
        ((argOpsC ns).zip (ns.map fun p => regVal w p.2.2)) q.1 = _
      rw [writeV_not_mem]
      · simp [upd]
      · intro p hp he
        obtain ⟨k, hk, hoperand⟩ := List.mem_map.mp (List.of_mem_zip hp).1
        exact hnot (List.mem_map.mpr ⟨k, hk, (congrArg Operand.vreg hoperand).trans he⟩)
    · exact ih htail hq (upd ρ j.1 (regVal w j.2.2))

/-- Register-passed arguments survive both entry phases when the fixed
operand receipt and the source ABI register agree. -/
theorem nativeEntryReg_held {dests : List Nat} {locs : List ArgLoc}
    {args : List Clif.Val} {ns : List (Nat × RegClass × Reg)} {ops : Array Operand}
    (hn : dests.Nodup) (hns : (ns.map (·.1)).Nodup)
    (hpins : argPairsC ns = nativeRegisterPins dests locs (args.map Clif.Val.ty))
    (hop : (MInst.args (argPairsC ns)).operands = .ok ops)
    {q : Nat × RegClass × Reg} (hq : q ∈ ns) {v : Clif.Val}
    (ρ : Nat → CV) (w : Arm.ArmState) (hv : VHolds v (regVal w q.2.2)) :
    VHolds v ((nativeStackSchedule dests locs args).foldl
      (fun file (p, _) => upd file p.dst (p.payload w))
      (vdefUpd ops ((argPairsC ns).map fun p => regVal w p.2) ρ) q.1) := by
  have hp : (.vreg q.1 q.2.1, q.2.2) ∈
      nativeRegisterPins dests locs (args.map Clif.Val.ty) := by
    rw [← hpins]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  rw [nativeEntryStack_preserves_pin hn hp, nativeArgsLookup hop hns hq]
  exact hv

private def nativeRegisterRows (ds : List Nat) (ls : List ArgLoc) (ts : List Clif.Ty) :
    List (Nat × RegClass × Reg) :=
  (ds.zip (ls.zip ts)).filterMap fun (d, l, t) =>
    match l with
    | .reg r => some (d, tyClass t, r)
    | .stack _ => none

private theorem nativeRegisterRows_pins (ds : List Nat) (ls : List ArgLoc) (ts : List Clif.Ty) :
    argPairsC (nativeRegisterRows ds ls ts) = nativeRegisterPins ds ls ts := by
  unfold argPairsC nativeRegisterRows nativeRegisterPins
  rw [List.map_filterMap]
  congr 1
  funext ⟨d, l, t⟩
  cases l <;> rfl

private theorem nativeRegisterRows_nodup {ds : List Nat} (ls : List ArgLoc) (ts : List Clif.Ty)
    (hn : ds.Nodup) : ((nativeRegisterRows ds ls ts).map (·.1)).Nodup := by
  induction ds generalizing ls ts with
  | nil => simp [nativeRegisterRows]
  | cons d ds ih =>
    obtain ⟨hd, ht⟩ := List.nodup_cons.mp hn
    cases ls with
    | nil => simp [nativeRegisterRows]
    | cons l ls =>
      cases ts with
      | nil => simp [nativeRegisterRows]
      | cons t ts =>
        cases l with
        | stack _ => exact ih ls ts ht
        | reg r =>
          change (d :: (nativeRegisterRows ds ls ts).map (·.1)).Nodup
          refine List.nodup_cons.mpr ⟨?_, ih ls ts ht⟩
          intro hm
          obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
          obtain ⟨⟨d', l, t⟩, hz, hr⟩ := List.mem_filterMap.mp hq
          cases l with
          | stack _ => cases hr
          | reg _ =>
            cases hr
            exact hd (he ▸ (List.of_mem_zip hz).1)

theorem nativeEntryReg_held_at {F : BitVec 64 → Prop} {f : Clif.Function}
    {ctx : Ctx} {rename : Reg → Reg} {vc : VCode} {dests : List Nat} {locs : List ArgLoc}
    {area : Nat} {args : List Clif.Val} {pins : List (Reg × Reg)} {ops : Array Operand}
    {w : Arm.ArmState} {ρ : Nat → CV} (h : NativeQArgsAtEntry F f.sig args w)
    (hc : nativeEntryStaticB f ctx rename vc locs area dests pins = true)
    (hop : (MInst.args pins).operands = .ok ops)
    {i d : Nat} {r : Reg} {v : Clif.Val}
    (hd : dests[i]? = some d) (hloc : locs[i]? = some (.reg r))
    (hv : args[i]? = some v) :
    VHolds v ((nativeStackSchedule dests locs args).foldl
      (fun file (q, _) => upd file q.dst (q.payload w))
      (vdefUpd ops (pins.map fun p => regVal w p.2) ρ) d) := by
  obtain ⟨hl, _, hn, _, hp, _, _, _, _, _⟩ := nativeEntryStaticB_sound hc
  obtain ⟨ls, bytes, hl', ht, _, hval⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hl.symm.trans hl'))
  have hz : (.reg r, v) ∈ locs.zip args :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hloc, hv⟩⟩
  rw [← ht, ← nativeRegisterRows_pins] at hp
  subst pins
  have hrow : (d, tyClass v.ty, r) ∈ nativeRegisterRows dests locs (args.map Clif.Val.ty) := by
    apply List.mem_filterMap.mpr
    refine ⟨(d, .reg r, v.ty), List.mem_iff_getElem?.mpr ⟨i, ?_⟩, rfl⟩
    exact List.getElem?_zip_eq_some.mpr ⟨hd,
      List.getElem?_zip_eq_some.mpr ⟨hloc, by simp [hv]⟩⟩
  exact nativeEntryReg_held hn (nativeRegisterRows_nodup _ _ hn) (nativeRegisterRows_pins _ _ _)
    hop hrow ρ w (hval (.reg r) v hz)

/-- The checked final entry register file holds every indexed source
parameter, regardless of whether the ABI placed it in a register or on the stack. -/
theorem nativeEntryParams_held {F : BitVec 64 → Prop} {f : Clif.Function}
    {ctx : Ctx} {rename : Reg → Reg} {vc : VCode} {dests : List Nat} {locs : List ArgLoc}
    {area : Nat} {args : List Clif.Val} {pins : List (Reg × Reg)} {ops : Array Operand}
    {w : Arm.ArmState} {ρ : Nat → CV} (h : NativeQArgsAtEntry F f.sig args w)
    (hc : nativeEntryStaticB f ctx rename vc locs area dests pins = true)
    (hop : (MInst.args pins).operands = .ok ops)
    {i d : Nat} {v : Clif.Val} (hd : dests[i]? = some d) (hv : args[i]? = some v) :
    VHolds v ((nativeStackSchedule dests locs args).foldl
      (fun file (q, _) => upd file q.dst (q.payload w))
      (vdefUpd ops (pins.map fun p => regVal w p.2) ρ) d) := by
  obtain ⟨hl, _, _, _, _, _, _, _, _, _⟩ := nativeEntryStaticB_sound hc
  have hlen : locs.length = args.length := by
    obtain ⟨ls, bytes, hl', _, hn, _⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hl.symm.trans hl'))
    exact hn
  have hi : i < locs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hv).1
  cases hloc : locs[i] with
  | reg r =>
    exact nativeEntryReg_held_at h hc hop hd ((List.getElem?_eq_getElem hi).trans (congrArg some hloc)) hv
  | stack off =>
    have hrow : (⟨d, tyClass v.ty, off, v.ty.bytes⟩, v) ∈ nativeStackSchedule dests locs args :=
      List.mem_filterMap.mpr ⟨(d, .stack off, v), List.mem_iff_getElem?.mpr ⟨i,
        List.getElem?_zip_eq_some.mpr ⟨hd,
          List.getElem?_zip_eq_some.mpr ⟨(List.getElem?_eq_getElem hi).trans (congrArg some hloc), hv⟩⟩⟩, rfl⟩
    exact nativeEntryStack_held h hc hrow

/-- The checked ABI entry establishes the source frame's value relation,
not just an indexed property about the stack and register schedules. -/
theorem nativeEntryValsHeld {F : BitVec 64 → Prop} {f : Clif.Function}
    {ctx : Ctx} {rename : Reg → Reg} {vc : VCode} {dests : List Nat} {locs : List ArgLoc}
    {area : Nat} {args : List Clif.Val} {pins : List (Reg × Reg)} {ops : Array Operand}
    {w : Arm.ArmState} {ρ : Nat → CV} {fr : Clif.Frame}
    (h : NativeQArgsAtEntry F f.sig args w)
    (hc : nativeEntryStaticB f ctx rename vc locs area dests pins = true)
    (hop : (MInst.args pins).operands = .ok ops)
    (hregs : Clif.Regs.empty.setMany dests args = some fr.regs) :
    ValsHeld fr ((nativeStackSchedule dests locs args).foldl
      (fun file (q, _) => upd file q.dst (q.payload w))
      (vdefUpd ops (pins.map fun p => regVal w p.2) ρ)) := by
  obtain ⟨_, _, hnd, _, _, _, _, _, _, _⟩ := nativeEntryStaticB_sound hc
  intro d v hv
  by_cases hd : d ∈ dests
  · obtain ⟨i, a, hdi, hai, hreg⟩ := Driver.setMany_mem hregs hnd d hd
    rw [hv] at hreg
    cases hreg
    exact nativeEntryParams_held h hc hop hdi hai
  · have he := Driver.setMany_other hregs hd
    rw [hv] at he
    cases he

end E2E
