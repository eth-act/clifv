import FV.E2E.I128StackSource
import FV.E2E.I128StackCompare
import FV.E2E.ProbeOffMemMachine

namespace E2E.I128Stack
open Backend Backend.Proof

/-- ABI result registers are fixed, but the physical stack-address register is checked from the
actual artifact. The shape has no writeback, address alias with an ABI operand, traps or calls. -/
inductive Body : Action → Type where
  | load (r : Nat) (hr : Small r) : Body .load
  | store (r : Nat) (hr : Small r) : Body .store
  | verify (r q : Nat) (hr : Small r) (hq : Small q) (hd : r ≠ q) : Body .verify

def Body.code {k : Action} (b : Body k) (off : Nat) : List Line :=
  match b with
  | .load r _ => [.ins (addrInsn r off), .ins (.ldp (.x 0) (.x 1) (pairMode r 0))]
  | .store r _ => [.ins (addrInsn r off), .ins (.stp (.x 0) (.x 1) (pairMode r 0))]
  | .verify r q _ _ _ =>
    [.ins (addrInsn r off), .ins (.stp (.x 0) (.x 1) (pairMode r 0)),
     .ins (addrInsn q off), .ins (.ldp (.x r) (.x q) (pairMode q 0))] ++ compareCode r q

private def address (u : Arm.ArmState) (off : Nat) : BitVec 64 := spOf u + BitVec.ofNat 64 off
private def addressState (u : Arm.ArmState) (r off : Nat) : Arm.ArmState :=
  Arm.w (.GPR (rnum r)) (address u off) (Arm.w .PC (Arm.r .PC u + 4#64) u)
private def stepPC (u v : Arm.ArmState) : Arm.ArmState := Arm.w .PC (Arm.r .PC u + 4#64) v

private theorem addr_val (u : Arm.ArmState) (r off : Nat) :
    pairAddr (addressState u r off) r 0 = address u off := by
  have e : xreg r (addressState u r off) = address u off := Arm.r_of_w_same
  rw [pairAddr, e]; simp

private theorem addr_other (u : Arm.ArmState) (r off : Nat) {fld : Arm.StateField}
    (hp : fld ≠ .PC) (hq : fld ≠ .GPR (rnum r)) : Arm.r fld (addressState u r off) = Arm.r fld u := by
  simp [addressState, Arm.r_of_w_different hp, Arm.r_of_w_different hq]

private theorem addr_input (u : Arm.ArmState) (off : Nat) {r : Nat} (hr : Small r) {j : Nat}
    (hj : j < 2) : xreg j (addressState u r off) = xreg j u :=
  addr_other u r off (by simp) (eq_register (by omega) (by have := hr.2; omega) (by have := hr.1; omega))

private theorem addr_mem (u : Arm.ArmState) (r off : Nat) : (addressState u r off).mem = u.mem := by
  simp [addressState, Arm.ArmState.mem_w_eq_mem]

private def bodyLoad (u : Arm.ArmState) (r off : Nat) : Arm.ArmState :=
  let v := addressState u r off
  stepPC v (readPair v (address u off) 0 1)
private def bodyStore (u : Arm.ArmState) (r off : Nat) : Arm.ArmState :=
  let v := addressState u r off
  stepPC v (writePair v (address u off) 0 1)

def postWord (k : Action) (off : Nat) (u : Arm.ArmState) : BitVec 128 :=
  match k with
  | .load => Arm.read_mem_bytes 16 (address u off) u
  | .store => word u
  | .verify => xreg 1 u ++ 1#64

def postMem (k : Action) (off : Nat) (u : Arm.ArmState) : Arm.ArmState :=
  if k.hasArg then writePair u (address u off) 0 1 else u

private theorem no_pc {f : Arm.StateField} (hf : f ≠ .PC) (u v : Arm.ArmState) :
    Arm.r f (stepPC u v) = Arm.r f v := Arm.r_of_w_different hf

private theorem load_effects {r off : Nat} (hr : Small r) (u : Arm.ArmState) :
    let w := bodyLoad u r off
    (∀ f, f ≠ .PC → f ≠ .GPR 0#5 → f ≠ .GPR 1#5 → f ≠ .GPR (rnum r) → Arm.r f w = Arm.r f u) ∧
    w.mem = u.mem ∧ xreg 0 w = (postWord .load off u).extractLsb' 0 64 ∧
    xreg 1 w = (postWord .load off u).extractLsb' 64 64 := by
  let v := addressState u r off
  let y := Arm.read_mem_bytes 16 (address u off) v
  have hy : y = postWord .load off u := read_mem_bytes_congr 16 _ (fun _ _ => congrFun (addr_mem u r off) _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hpc h0 h1 hp
    have h0' : f ≠ .GPR (rnum 0) := h0
    have h1' : f ≠ .GPR (rnum 1) := h1
    simp only [bodyLoad, no_pc hpc, readPair, Arm.r_of_w_different h1', Arm.r_of_w_different h0']
    exact addr_other u r off hpc hp
  · simp [bodyLoad, stepPC, readPair, addr_mem, Arm.ArmState.mem_w_eq_mem]
  · change Arm.r (.GPR (rnum 0)) (stepPC v (readPair v (address u off) 0 1)) = _
    simp only [no_pc (by decide : Arm.StateField.GPR (rnum 0) ≠ .PC), readPair,
      Arm.r_of_w_different (by decide : Arm.StateField.GPR (rnum 0) ≠ .GPR (rnum 1)), Arm.r_of_w_same]
    exact congrArg (fun q : BitVec 128 => q.extractLsb' 0 64) hy
  · change Arm.r (.GPR (rnum 1)) (stepPC v (readPair v (address u off) 0 1)) = _
    simp only [no_pc (by decide : Arm.StateField.GPR (rnum 1) ≠ .PC), readPair, Arm.r_of_w_same]
    exact congrArg (fun q : BitVec 128 => q.extractLsb' 64 64) hy

private theorem store_effects {r off : Nat} (hr : Small r) (u : Arm.ArmState) :
    let w := bodyStore u r off
    (∀ f, f ≠ .PC → f ≠ .GPR (rnum r) → Arm.r f w = Arm.r f u) ∧
    w.mem = (postMem .store off u).mem := by
  refine ⟨fun f hp hr' => ?_, ?_⟩
  · simpa only [bodyStore, no_pc hp, writePair, Arm.r_of_write_mem_bytes] using addr_other u r off hp hr'
  · simp [bodyStore, stepPC, writePair, postMem, Action.hasArg, Arm.ArmState.mem_w_eq_mem,
      Arm.Memory.write_mem_bytes_eq_mem_write_bytes, addr_input u off hr (by decide : 0 < 2),
      addr_input u off hr (by decide : 1 < 2), addr_mem]

private theorem eq_small {m n : Nat} (hn : n < 32) (hm : Small m) (hne : n ≠ m) :
    Arm.StateField.GPR (rnum n) ≠ .GPR (rnum m) :=
  eq_register hn (by have := hm.2; omega) hne

private theorem load_readback (env : Env) {r q off : Nat} (hr : Small r) (hq : Small q)
    (hd : r ≠ q) (hoff : off < 4096) (u : Arm.ArmState) :
    ∃ t, StepsOk env (Body.code (.verify r q hr hq hd) off) u t ∧
      (∀ f, f ≠ .PC → f ≠ .GPR 0#5 → f ≠ .GPR (rnum r) → f ≠ .GPR (rnum q) →
        (∀ i, f ≠ .FLAG i) → Arm.r f t = Arm.r f u) ∧
      xreg 0 t = 1#64 ∧ t.mem = (postMem .verify off u).mem := by
  let a := addressState u r off
  let v := bodyStore u r off
  let w := addressState v q off
  let z := stepPC w (readPair w (address v off) r q)
  let e₁ := {env with pc := env.pc + 4}
  let e₂ := {env with pc := env.pc + 8}
  let e₃ := {env with pc := env.pc + 12}
  let e₄ := {env with pc := env.pc + 16}
  have hst := steps_store e₁ (r := r) (off := 0) (by have := hr.2; omega) (by decide) none a
  have ha : pairAddr a r 0 = address u off := addr_val u r off
  rw [ha] at hst
  obtain ⟨hk, hm⟩ := store_effects (off := off) hr u
  have hvsp : spOf v = spOf u :=
    hk _ (by decide) (eq_small (by decide) hr (by have := hr.2; omega))
  have haddr : address v off = address u off := by simp [address, hvsp]
  have hld := steps_load e₃ (r := q) (lo := r) (hi := q) (off := 0)
    (by have := hq.2; omega) (by have := hr.2; omega) (by have := hq.2; omega) hd (by decide) none w
  have hv : pairAddr w q 0 = address v off := addr_val v q off
  rw [hv] at hld
  have hregs {f : Arm.StateField} (hp : f ≠ .PC) (ht : f ≠ .GPR (rnum r)) (hu : f ≠ .GPR (rnum q)) :
      Arm.r f z = Arm.r f u := by
    simp only [z, no_pc hp, readPair, Arm.r_of_w_different ht, Arm.r_of_w_different hu]
    exact (addr_other v q off hp hu).trans (hk _ hp ht)
  have e0 : xreg 0 z = xreg 0 u := hregs (by decide)
    (eq_small (by decide) hr (by have := hr.1; omega)) (eq_small (by decide) hq (by have := hq.1; omega))
  have e1 : xreg 1 z = xreg 1 u := hregs (by decide)
    (eq_small (by decide) hr (by have := hr.1; omega)) (eq_small (by decide) hq (by have := hq.1; omega))
  have hrd : Arm.read_mem_bytes 16 (address v off) w = word u := by
    rw [haddr, read_mem_bytes_congr 16 _ (fun _ _ => congrFun ((addr_mem v q off).trans hm) _)]
    exact Arm.read_mem_bytes_of_write_mem_bytes_same (by decide)
  have elo : xreg r z = xreg 0 z := by
    rw [e0]
    change Arm.r (.GPR (rnum r)) (stepPC w (readPair w (address v off) r q)) = _
    rw [no_pc (by simp), readPair, Arm.r_of_w_different
      (eq_small (by have := hr.2; omega) hq hd), Arm.r_of_w_same, hrd]
    exact BitVec.extractLsb'_append_eq_right
  have ehi : xreg q z = xreg 1 z := by
    rw [e1]
    change Arm.r (.GPR (rnum q)) (stepPC w (readPair w (address v off) r q)) = _
    rw [no_pc (by simp), readPair, Arm.r_of_w_same, hrd]
    exact BitVec.extractLsb'_append_eq_left
  obtain ⟨t, ht, ht0, htm, htf⟩ := compare_steps e₄ hr hq z elo ehi
  refine ⟨t, ?_, ?_, ht0, ?_⟩
  · exact StepsOk.append (StepsOk.append (StepsOk.append (StepsOk.append
      (steps_addr env hr hoff u) hst) (steps_addr e₂ hq hoff v)) hld) ht
  · intro f hp h0 hr' hq' hf
    exact (htf f hp h0 hf).trans (hregs hp hr' hq')
  · have hzm : z.mem = v.mem := by simp [z, stepPC, readPair, w, addr_mem, Arm.ArmState.mem_w_eq_mem]
    exact htm.trans (hzm.trans hm)

private theorem body_steps {k : Action} (b : Body k) {off : Nat} (hoff : off < 4096) (env : Env)
    (u : Arm.ArmState) :
    ∃ v, StepsOk env (b.code off) u v ∧ spOf v = spOf u ∧
      (∀ n, 19 ≤ n → n < 29 → xreg n v = xreg n u) ∧
      (∀ n : BitVec 5, Arm.r (.SFP n) v = Arm.r (.SFP n) u) ∧
      xreg 0 v = (postWord k off u).extractLsb' 0 64 ∧ xreg 1 v = (postWord k off u).extractLsb' 64 64 ∧
      v.mem = (postMem k off u).mem := by
  let e := {env with pc := env.pc + 4}
  cases b with
  | load r hr =>
    have h := steps_load e (r := r) (lo := 0) (hi := 1) (off := 0) (by have := hr.2; omega)
      (by decide) (by decide) (by decide) (by decide) none (addressState u r off)
    rw [addr_val] at h
    obtain ⟨hk, hm, hl, hh⟩ := load_effects (off := off) hr u
    refine ⟨bodyLoad u r off, StepsOk.append (steps_addr env hr hoff u) h, ?_, ?_, ?_, hl, hh, hm⟩
    · exact hk _ (by decide) (by decide) (by decide)
        (eq_small (n := 31) (by decide) hr (by have := hr.2; omega))
    · intro n hn hn'
      exact hk _ (by simp) (eq_register (by omega) (by decide) (by omega))
        (eq_register (by omega) (by decide) (by omega))
        (eq_register (by omega) (by have := hr.2; omega) (by have := hr.2; omega))
    · exact fun _ => hk _ (by simp) (by simp) (by simp) (by simp)
  | store r hr =>
    have h := steps_store e (r := r) (off := 0) (by have := hr.2; omega) (by decide) none (addressState u r off)
    rw [addr_val] at h
    obtain ⟨hk, hm⟩ := store_effects (off := off) hr u
    refine ⟨bodyStore u r off, StepsOk.append (steps_addr env hr hoff u) h, ?_, ?_, ?_, ?_, ?_, hm⟩
    · exact hk _ (by decide) (eq_small (n := 31) (by decide) hr (by have := hr.2; omega))
    · intro n hn hn'
      exact hk _ (by simp) (eq_register (by omega) (by have := hr.2; omega) (by have := hr.2; omega))
    · exact fun _ => hk _ (by simp) (by simp)
    · exact (hk _ (by decide) (eq_register (by decide) (by have := hr.2; omega) (by have := hr.1; omega))).trans
        (BitVec.extractLsb'_append_eq_right.symm)
    · exact (hk _ (by decide) (eq_register (by decide) (by have := hr.2; omega) (by have := hr.1; omega))).trans
        (BitVec.extractLsb'_append_eq_left.symm)
  | verify r q hr hq hd =>
    obtain ⟨v, hs, hk, hlo, hm⟩ := load_readback env hr hq hd hoff u
    refine ⟨v, hs, ?_, ?_, ?_, ?_, ?_, hm⟩
    · exact hk _ (by decide) (by decide)
        (eq_small (by decide) hr (by have := hr.2; omega))
        (eq_small (by decide) hq (by have := hq.2; omega)) (by simp)
    · intro n hn hn'
      exact hk _ (by simp) (eq_register (by omega) (by decide) (by omega))
        (eq_small (by omega) hr (by have := hr.2; omega))
        (eq_small (by omega) hq (by have := hq.2; omega)) (by simp)
    · exact fun _ => hk _ (by simp) (by simp) (by simp) (by simp) (by simp)
    · exact hlo.trans BitVec.extractLsb'_append_eq_right.symm
    · exact (hk _ (by decide) (by decide)
          (eq_small (by decide) hr (by have := hr.1; omega))
          (eq_small (by decide) hq (by have := hq.1; omega)) (by simp)).trans
        BitVec.extractLsb'_append_eq_left.symm

private theorem record_toNat {s : Arm.ArmState} {j : Nat} (hj : j < 16) (hs : 16 ≤ (spOf s).toNat) :
    (spOf s - 16#64 + BitVec.ofNat 64 j).toNat = (spOf s).toNat - 16 + j := by
  have h16 : (16#64 : BitVec 64) ≤ spOf s := by simpa [BitVec.le_def] using hs
  have hsp := (spOf s).isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h16]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (by change (spOf s).toNat - 16 + j < 2^64; omega)

/-- The proof uses the original SP and checks the entire 16-byte operation below the frame
record. No premise says the source and the frame record have compatible aliases. -/
theorem Body.run {k : Action} (b : Body k) {fa : FnAsm} {fb : FnBin} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {size off : Nat} {l : Lbl}
    (hl : fa.layout = .ok fb) (hshape : fa.lines.toList = .label l :: ProbeOff.leafLines size (b.code off))
    (hent : AbiEntry fb base ra s) (hroom : size + 16 ≤ (spOf s).toNat) (hal : size % 16 = 0)
    (hbound : off + 16 ≤ size) (hoff : off < 4096) :
    ∃ n, ArmRet ra s (runX (ArmStepX X H fa) n s) ∧
      ∃ u, spOf u = spOf s - 16#64 - BitVec.ofNat 64 size ∧ word u = word s ∧
        (∀ a, ¬ ProbeOff.FrameRecord s a → u.mem a = s.mem a) ∧
        word (runX (ArmStepX X H fa) n s) = postWord k off u ∧
        (runX (ArmStepX X H fa) n s).mem = (postMem k off u).mem := by
  have hbody : ∀ line ∈ b.code off, ∃ i t, line = .ins i t ∧ i.hooked = false := by
    cases b <;> by_cases hz : off = 0 <;>
      simp [Body.code, addrInsn, hz, compareCode, cmp, ccmp, cset, Insn.hooked]
  obtain ⟨n, hret, u, hsp, h0, h1, hbefore, hlo, hhi, hmem⟩ :=
    ProbeOff.leaf_run_wide_effect (X := X) (H := H)
      (postLo := fun v => (postWord k off v).extractLsb' 0 64)
      (postHi := fun v => (postWord k off v).extractLsb' 64 64) (postMem := fun v => (postMem k off v).mem)
      hl hshape hent hroom hal hbody fun env u _ hsp => by
        obtain ⟨v, steps, hs, hg, hf, hlo, hhi, hm⟩ := body_steps b hoff env u
        refine ⟨v, steps, hs, hg, hf, ?_, hlo, hhi, hm⟩
        intro j hj
        rw [hm, postMem]
        split
        · have ha := ProbeOff.slotAddr_toNat hsp hroom (by omega : off + 8 ≤ size)
          change (address u off).toNat = _ at ha
          have hrec := record_toNat hj (by omega : 16 ≤ (spOf s).toNat)
          have hs := (spOf s).isLt
          have hlim : (address u off).toNat + 16 ≤ 2^64 := by rw [ha]; omega
          have hsep : ¬ ((address u off).toNat ≤ (spOf s - 16#64 + BitVec.ofNat 64 j).toNat ∧
              (spOf s - 16#64 + BitVec.ofNat 64 j).toNat < (address u off).toNat + 16) := by
            rw [hrec, ha]; omega
          simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ite_eq_right hsep, writePair,
            Arm.ArmState.read_mem_eq_mem_read, Arm.Memory.read, Arm.read_store]
            using read_mem_write_mem_bytes (A := (address u off).toNat)
              (a := (spOf s - 16#64 + BitVec.ofNat 64 j).toNat) (word u) u hlim (BitVec.isLt _)
        · rfl
  refine ⟨n, hret, u, hsp, by simp only [word, h0, h1], fun a h => hbefore a (fun j hj eq => h ⟨j, hj, eq⟩), ?_, hmem⟩
  rw [word, hlo, hhi]
  exact BitVec.extractLsb'_append_extractLsb'

end E2E.I128Stack
