import FV.E2E.I128StackMachine

namespace E2E.I128StackTrap
open Backend Backend.Proof I128Stack
set_option autoImplicit false

abbrev trapMark : Option Clif.TrapCode := some .heapOob

def storeLine (r off : Nat) : Line := .ins (.stp (.x 0) (.x 1) (pairMode r off)) trapMark

def bodyCode (r q off : Nat) : List Line :=
  [.ins (addrInsn r 0), storeLine r off, .ins (.ldp (.x r) (.x q) (pairMode r off)) trapMark] ++ compareCode r q

structure Machine (size off : Nat) (fa : FnAsm) where
  label : Lbl
  r : Nat
  q : Nat
  small : Small r
  small' : Small q
  distinct : r ≠ q
  pairOff : PairOff off
  below : off + 16 ≤ size
  aligned : size % 16 = 0
  bin : FnBin
  lines : fa.lines.toList = .label label :: ProbeOff.leafLines size (bodyCode r q off)
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = [⟨4 * ((prologueLines [] size .off).length+1), .heapOob⟩,
    ⟨4 * ((prologueLines [] size .off).length+2), .heapOob⟩]

def checkMachine (size off : Nat) (fa : FnAsm) : Option (Machine size off fa) := do
  let .label l :: _ := fa.lines.toList | none
  let start := 1 + (prologueLines [] size .off).length
  let .ins (.mov true (.x r) .sp) none ← fa.lines[start]? | none
  let .ins (.ldp (.x _) (.x q) _) _ ← fa.lines[start+2]? | none
  if h : Small r ∧ Small q ∧ r ≠ q ∧ PairOff off ∧ off + 16 ≤ size ∧ size % 16 = 0 ∧
      fa.lines.toList = .label l :: ProbeOff.leafLines size (bodyCode r q off) then
    let ⟨hr,hq,hn,ho,hb,ha,hl⟩ := h
    match he : fa.layout with
    | .ok b =>
      if ht : b.relocs = [] ∧ b.traps = [⟨4*((prologueLines [] size .off).length+1),.heapOob⟩,
          ⟨4*((prologueLines [] size .off).length+2),.heapOob⟩] then
        some ⟨l,r,q,hr,hq,hn,ho,hb,ha,b,hl,he,ht.1,ht.2⟩
      else none
    | .error _ => none
  else none

private def setPC (u v : Arm.ArmState) : Arm.ArmState := Arm.w .PC (Arm.r .PC u+4#64) v
private def ptrState (r : Nat) (u : Arm.ArmState) : Arm.ArmState :=
  Arm.w (.GPR (rnum r)) (spOf u) (setPC u u)

def addr (u : Arm.ArmState) (off : Nat) : BitVec 64 := spOf u + BitVec.ofNat 64 off

def memAfter (u : Arm.ArmState) (off : Nat) : Arm.ArmState := writePair u (addr u off) 0 1

private theorem r_small_ne {j r : Nat} (hj : j < 32) (hr : Small r) (hne : j ≠ r) :
    (.GPR (rnum j) : Arm.StateField) ≠ .GPR (rnum r) := eq_register hj (by have := hr.2; omega) hne

private theorem ptrSteps (env : Env) {r : Nat} (hr : Small r) (u : Arm.ArmState) :
    StepsOk env [.ins (addrInsn r 0)] u (ptrState r u) := by
  simpa [ptrState,setPC] using steps_addr env hr (off := 0) (by decide) u

private theorem ptrAt (r off : Nat) (u : Arm.ArmState) : pairAddr (ptrState r u) r off = addr u off := by
  unfold pairAddr addr
  rw [show xreg r (ptrState r u) = spOf u from Arm.r_of_w_same]

private theorem ptrOther (u : Arm.ArmState) (r : Nat) {f : Arm.StateField} (hp : f ≠ .PC)
    (hr : f ≠ .GPR (rnum r)) : Arm.r f (ptrState r u) = Arm.r f u := by
  simp [ptrState,setPC,Arm.r_of_w_different hp,Arm.r_of_w_different hr]

private theorem bodySteps (env : Env) {r q off : Nat} (hr : Small r) (hq : Small q) (hn : r ≠ q)
    (ho : PairOff off) (u : Arm.ArmState) :
    ∃ v, StepsOk env (bodyCode r q off) u v ∧
      (∀ f, f ≠ .PC → f ≠ .GPR 0#5 → f ≠ .GPR (rnum r) → f ≠ .GPR (rnum q) →
        (∀ i, f ≠ .FLAG i) → Arm.r f v = Arm.r f u) ∧
      xreg 0 v = 1#64 ∧ v.mem = (memAfter u off).mem := by
  let a := ptrState r u
  let v := setPC a (writePair a (addr u off) 0 1)
  let z := setPC v (readPair v (addr u off) r q)
  have hst := steps_store {env with pc := env.pc+4} (r := r) (off := off)
    (by have := hr.2; omega) ho trapMark a
  rw [show pairAddr a r off = addr u off from ptrAt r off u] at hst
  have keepV {f : Arm.StateField} (hp : f ≠ .PC) (ht : f ≠ .GPR (rnum r)) : Arm.r f v = Arm.r f u := by
    simp only [v,setPC,Arm.r_of_w_different hp,writePair,Arm.r_of_write_mem_bytes]
    exact ptrOther _ _ hp ht
  have e0 : xreg 0 a = xreg 0 u := ptrOther _ _ (by decide)
    (r_small_ne (by decide) hr (by have := hr.1; omega))
  have e1 : xreg 1 a = xreg 1 u := ptrOther _ _ (by decide)
    (r_small_ne (by decide) hr (by have := hr.1; omega))
  have vm : v.mem = (memAfter u off).mem := by
    have am : a.mem = u.mem := by simp [a,ptrState,setPC,Arm.ArmState.mem_w_eq_mem]
    simp only [v,setPC,memAfter,writePair,Arm.ArmState.mem_w_eq_mem,
      Arm.Memory.write_mem_bytes_eq_mem_write_bytes,e0,e1,am]
  have base : xreg r v = xreg r a := by
    simp [v,setPC,xreg,Arm.r_of_w_different,writePair,Arm.r_of_write_mem_bytes]
  have address : pairAddr v r off = addr u off := by
    rw [pairAddr,base]
    exact ptrAt r off u
  have hld := steps_load {env with pc := env.pc+8} (r := r) (lo := r) (hi := q) (off := off)
    (by have := hr.2; omega) (by have := hr.2; omega) (by have := hq.2; omega) hn ho trapMark v
  rw [address] at hld
  have keepZ {f : Arm.StateField} (hp : f ≠ .PC) (ht : f ≠ .GPR (rnum r)) (hu : f ≠ .GPR (rnum q)) :
      Arm.r f z = Arm.r f u := by
    simp only [z,setPC,readPair,Arm.r_of_w_different hp,Arm.r_of_w_different ht,Arm.r_of_w_different hu]
    exact keepV hp ht
  have x0 : xreg 0 z = xreg 0 u := keepZ (by decide)
    (r_small_ne (by decide) hr (by have := hr.1; omega)) (r_small_ne (by decide) hq (by have := hq.1; omega))
  have x1 : xreg 1 z = xreg 1 u := keepZ (by decide)
    (r_small_ne (by decide) hr (by have := hr.1; omega)) (r_small_ne (by decide) hq (by have := hq.1; omega))
  have read : Arm.read_mem_bytes 16 (addr u off) v = word u := by
    rw [read_mem_bytes_congr 16 _ (fun _ _ => congrFun vm _)]
    exact Arm.read_mem_bytes_of_write_mem_bytes_same (by decide)
  have lo : xreg r z = xreg 0 z := by
    rw [x0]
    change Arm.r (.GPR (rnum r)) (setPC v (readPair v (addr u off) r q)) = _
    simp only [setPC,Arm.r_of_w_different (by simp : (.GPR (rnum r) : Arm.StateField) ≠ .PC),readPair,
      Arm.r_of_w_different (r_small_ne (by have := hr.2; omega) hq hn),Arm.r_of_w_same,read]
    exact BitVec.extractLsb'_append_eq_right
  have hi : xreg q z = xreg 1 z := by
    rw [x1]
    change Arm.r (.GPR (rnum q)) (setPC v (readPair v (addr u off) r q)) = _
    simp only [setPC,Arm.r_of_w_different (by simp : (.GPR (rnum q) : Arm.StateField) ≠ .PC),readPair,
      Arm.r_of_w_same,read]
    exact BitVec.extractLsb'_append_eq_left
  obtain ⟨t,ht,ht0,hm,hfields⟩ := compare_steps {env with pc := env.pc+12} hr hq z lo hi
  refine ⟨t,?_,fun f hp h0 hr' hq' hf => (hfields f hp h0 hf).trans (keepZ hp hr' hq'),ht0,?_⟩
  · exact StepsOk.append (StepsOk.append (StepsOk.append (ptrSteps env hr u) hst) hld) ht
  · exact hm.trans (by simpa [z,setPC,readPair,Arm.ArmState.mem_w_eq_mem] using vm)

private theorem recordNat {s : Arm.ArmState} {j : Nat} (hj : j < 16) (h : 16 ≤ (spOf s).toNat) :
    (spOf s - 16#64 + BitVec.ofNat 64 j).toNat = (spOf s).toNat-16+j := by
  have h16 : (16#64 : BitVec 64) ≤ spOf s := by simpa [BitVec.le_def] using h
  have hs := (spOf s).isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h16]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (by change (spOf s).toNat - 16 + j < 2^64; omega)

/-- Success executes the actual frame and both checked pair instructions. -/
theorem Machine.run {fa : FnAsm} {size off : Nat} (q : Machine size off fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry q.bin base ra s)
    (room : size+16 ≤ (spOf s).toNat) :
    ∃ n, let final := runX (ArmStepX X H fa) n s
      ArmRet ra s final ∧ xreg 0 final = 1#64 ∧
      ∃ u, spOf u = spOf s-16#64-BitVec.ofNat 64 size ∧ word u = word s ∧
        (∀ a, ¬ ProbeOff.FrameRecord s a → u.mem a = s.mem a) ∧ final.mem = (memAfter u off).mem := by
  have lines : ∀ ln ∈ bodyCode q.r q.q off, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
    simp [bodyCode,storeLine,compareCode,cmp,ccmp,cset,addrInsn,Insn.hooked]
  obtain ⟨n,hret,u,hsp,hlo,hhi,hbefore,hres,_,hm⟩ := ProbeOff.leaf_run_wide_effect (X := X) (H := H)
    (postLo := fun _ => 1#64) (postHi := xreg 1) (postMem := fun v => (memAfter v off).mem)
    q.layout q.lines entry room q.aligned lines (fun e u _ hsp => by
      obtain ⟨v,hs,hkept,hret,hm⟩ := bodySteps e q.small q.small' q.distinct q.pairOff u
      have kept {j : Nat} (hj : j < 32) (h0 : j ≠ 0) (hr : j ≠ q.r) (hq : j ≠ q.q) : xreg j v = xreg j u :=
        hkept _ (by simp) (eq_register hj (by decide) h0) (r_small_ne hj q.small hr) (r_small_ne hj q.small' hq) (by simp)
      have rlt := q.small.2
      have qlt := q.small'.2
      have rge := q.small.1
      have qge := q.small'.1
      refine ⟨v,hs,kept (by decide) (by decide) (by omega) (by omega),
        fun n hn ht => kept (by omega) (by omega) (by omega) (by omega),
        fun _ => hkept _ (by simp) (by simp) (by simp) (by simp) (by simp),?_,hret,
        kept (by decide) (by decide) (by omega) (by omega),hm⟩
      intro j hj
      rw [hm]
      have bound := q.below
      have ha : (addr u off).toNat = (spOf s).toNat-16-size+off := ProbeOff.slotAddr_toNat hsp room (by omega)
      have hr := recordNat hj (by omega : 16 ≤ (spOf s).toNat)
      have hspMax := (spOf s).isLt
      have hlim : (addr u off).toNat + 16 ≤ 2^64 := by rw [ha]; omega
      have hsep : ¬ ((addr u off).toNat ≤ (spOf s-16#64+BitVec.ofNat 64 j).toNat ∧
          (spOf s-16#64+BitVec.ofNat 64 j).toNat < (addr u off).toNat+16) := by rw [ha,hr]; omega
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,ite_eq_right hsep,memAfter,writePair,
        Arm.ArmState.read_mem_eq_mem_read,Arm.Memory.read,Arm.read_store] using
        read_mem_write_mem_bytes (A := (addr u off).toNat) (a := (spOf s-16#64+BitVec.ofNat 64 j).toNat)
          (word u) u hlim (BitVec.isLt _))
  exact ⟨n,hret,hres,u,hsp,by simp only [word,hlo,hhi],fun a h => hbefore a (fun j hj he => h ⟨j,hj,he⟩),hm⟩

def concreteAddr (s : Arm.ArmState) (size off : Nat) : BitVec 64 :=
  spOf s - 16#64 - BitVec.ofNat 64 size + BitVec.ofNat 64 off

theorem concreteAddr_toNat {s : Arm.ArmState} {size off : Nat}
    (room : size+16 ≤ (spOf s).toNat) (bound : off+16 ≤ size) :
    (concreteAddr s size off).toNat = (spOf s).toNat-16-size+off := by
  have hs := (spOf s).isLt
  rw [concreteAddr,BitVec.toNat_add,ProbeOff.bodySp_toNat room,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

end E2E.I128StackTrap
