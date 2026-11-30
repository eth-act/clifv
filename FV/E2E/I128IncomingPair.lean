import FV.E2E.I128Bmask
import FV.E2E.I128CondConsumers
import FV.E2E.ProbeOffMachine
import FV.Backend.Lowering.StockI128

namespace E2E.I128IncomingPair
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

private def tys : List Clif.Ty := [.i128,.i128,.i128,.i64,.i128]

def args (s : Arm.ArmState) (pair : BitVec 128) : List Clif.Val :=
  [Width.w128.read 0 s, Width.w128.read 2 s, Width.w128.read 4 s, Width.w64.read 6 s, ⟨.i128,pair⟩]

def incoming (s : Arm.ArmState) (pair : BitVec 128) : Prop := StackArgAt ⟨.i128,pair⟩ 0 s

/-- The 16-byte frame record is outside the valid source memory. The incoming argument
and its ABI bytes are above that record, at the caller's stack pointer. -/
def FramePrivate (cm : Clif.Mem) (s : Arm.ArmState) : Prop :=
  ∀ addr, cm.valid addr 1 → ∀ j < 16, BitVec.ofNat 64 addr ≠ spOf s - 16#64 + BitVec.ofNat 64 j

structure Source (f : Clif.Function) where
  block : Clif.Block
  x0 : Clif.ValueId
  x1 : Clif.ValueId
  x2 : Clif.ValueId
  x3 : Clif.ValueId
  last : Clif.ValueId
  blocks : f.blocks = [block]
  params : block.params = [(x0,.i128),(x1,.i128),(x2,.i128),(x3,.i64),(last,.i128)]
  body : block.body = []
  ret : block.term = .ret [last]
  slots : f.slots = []
  signature : f.sig.params = tys.map (fun t => {ty := t}) ∧ f.sig.returns = [{ty := .i128}]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x0,.i128),(x1,.i128),(x2,.i128),(x3,.i64),(last,.i128)] := b.params | none
  if h : f.blocks = [b] ∧ b.params = [(x0,.i128),(x1,.i128),(x2,.i128),(x3,.i64),(last,.i128)] ∧
      b.body = [] ∧ b.term = .ret [last] ∧ f.slots = [] ∧
      f.sig.params = tys.map (fun t => {ty := t}) ∧ f.sig.returns = [{ty := .i128}] then
    let ⟨hb,hp,hi,ht,hs,ha,hr⟩ := h
    some ⟨b,x0,x1,x2,x3,last,hb,hp,hi,ht,hs,ha,hr⟩
  else none

theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok ([[(.reg (.x 0),8),(.reg (.x 1),8)],
      [(.reg (.x 2),8),(.reg (.x 3),8)],[(.reg (.x 4),8),(.reg (.x 5),8)],[(.reg (.x 6),8)],
      [(.stack 0,8),(.stack 8,8)]],16) ∧ Stock.retLocs128 f.sig = .ok [[.x 0,.x 1]] := by
  constructor
  · unfold Stock.sigArgLocs128
    rw [a.signature.1]
    rfl
  · unfold Stock.retLocs128
    rw [a.signature.2]
    rfl

theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State} {pair : BitVec 128}
    (entered : ClifEntry f (args s pair) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 1) cs = .returned [⟨.i128,pair⟩] cs.mem.leave := by
  obtain ⟨b,hb,hbody,hterm,_,hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?,a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have read : cs.frame.regs a.last = some ⟨.i128,pair⟩ := by
    simp only [List.map_cons,List.map_nil,args,Clif.Regs.setMany] at hregs
    rw [← Option.some.inj hregs]
    simp
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128] := by
    rw [entered.func,a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  simp [Clif.runLoop_succ,Clif.step,hbody,a.body,hterm,a.ret,Clif.stepTerm,Clif.Frame.getMany,
    Clif.Frame.get,read,Clif.Res.ofOption,bind,Clif.Res.bind,pure,Clif.checkTys,Clif.returnValues,
    hs,hr,hm,entered.callers]

private def ld (d : Gpr) (off : Nat) : Insn := .load .uload64 (g d) (.unscaled .sp off)

def body : List Line := [.ins (ld 0 16), .ins (ld 1 24)]

private theorem bodyLines : ∀ ln ∈ body, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  simp only [body,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact ⟨_,_,rfl,rfl⟩

private theorem ldStep (e : Env) (s : Arm.ArmState) (d : Gpr) (off : Nat) (hf : off < 256)
    (hal : Arm.CheckSPAlignment s) :
    StepsOk e [.ins (ld d off)] s (put d (Arm.read_mem_bytes 8 (spOf s + BitVec.ofNat 64 off) s) s) := by
  have hm : FinalAM 8 (.unscaled .sp off) := ⟨by simp [BaseOk], by omega, by omega⟩
  obtain ⟨i,enc,exec⟩ := exec_load_line e ⟨0,0⟩ .uload64 (by decide) d.val (gprBound d)
    (.unscaled .sp off) hm s (fun _ => hal)
  have he : Arm.exec_inst i s = put d (Arm.read_mem_bytes 8 (spOf s + BitVec.ofNat 64 off) s) s := by
    rw [exec,put,nextPC,rn,Arm.w_of_w_commute (by simp)]
    simp [ldX,AMode.addr,LoadOp.bytes,regX,spOf,BitVec.ofInt_natCast]
  exact ins_put enc he

private theorem pairSteps (entry : Arm.ArmState) (e : Env) (u : Arm.ArmState) (hal : Arm.CheckSPAlignment u)
    (hs : spOf u = spOf entry - 16#64 - BitVec.ofNat 64 0) :
    ∃ v, StepsOk e body u v ∧ spOf v = spOf u ∧
      (∀ n, 19 ≤ n → n < 29 → xreg n v = xreg n u) ∧
      (∀ n : BitVec 5, Arm.r (.SFP n) v = Arm.r (.SFP n) u) ∧
      (∀ j < 16, v.mem (spOf entry - 16#64 + BitVec.ofNat 64 j) = u.mem (spOf entry - 16#64 + BitVec.ofNat 64 j)) ∧
      xreg 0 v = Arm.read_mem_bytes 8 (spOf entry) u ∧
      xreg 1 v = Arm.read_mem_bytes 8 (spOf entry + 8#64) u ∧ v.mem = u.mem := by
  let lo := Arm.read_mem_bytes 8 (spOf entry) u
  let hi := Arm.read_mem_bytes 8 (spOf entry + 8#64) u
  let t := put 0 lo u
  let v := put 1 hi t
  have ht := ldStep e u 0 16 (by decide) hal
  have hloA : spOf u + BitVec.ofNat 64 16 = spOf entry := by rw [hs]; bv_omega
  rw [hloA] at ht
  have memT : t.mem = u.mem := (put_keeps 0 lo u).1
  have spT : spOf t = spOf u := by
    simp [t,put,nextPC,spOf,rn,Arm.r_of_w_different]
  have halal : Arm.CheckSPAlignment t := by rw [checkSP_iff,spT]; rwa [checkSP_iff] at hal
  have hv := ldStep {e with pc := e.pc+4} t 1 24 (by decide) halal
  have hhiA : spOf t + BitVec.ofNat 64 24 = spOf entry + 8#64 := by rw [spT,hs]; bv_omega
  rw [hhiA, show Arm.read_mem_bytes 8 (spOf entry + 8#64) t = hi from
    read_mem_bytes_congr _ _ (fun _ _ => congrFun memT _)] at hv
  have kk := (put_keeps 0 lo u).trans (put_keeps 1 hi t)
  have abi := kk.abi
  refine ⟨v,StepsOk.append ht hv,abi.sp,?_,?_,fun _ _ => congrFun kk.1 _,?_,put_same 1 hi t,kk.1⟩
  · intro n hn hn'
    apply abi.savedX
    simp only [calleeSavedX,List.mem_map,List.mem_range]
    exact ⟨n-19,by omega,by omega⟩
  · intro n
    exact kk.2 (.SFP n) (by simp) (by simp) (by rintro ⟨_,he⟩; cases he)
  · exact (put_other (q := 0) (by decide) hi t).trans (put_same 0 lo u)

private theorem readPair (s : Arm.ArmState) (a : BitVec 64) :
    Arm.read_mem_bytes 8 (a+8#64) s ++ Arm.read_mem_bytes 8 a s = Arm.read_mem_bytes 16 a s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Arm.Memory.State.read_mem_bytes_eq_mem_read_bytes,BitVec.getLsbD_append,
    Arm.Memory.getLsbD_read_bytes (by decide : 8 ≤ 2^64), Arm.Memory.getLsbD_read_bytes (by decide : 16 ≤ 2^64)]
  by_cases h : i < 64
  · simp [h,show i < 16 * 8 by omega]
  · have h' : i - 8 * 8 < 8 * 8 := by omega
    have eqDiv : 8 + (i-64)/8 = i/8 := by omega
    have eqMod : (i-64)%8 = i%8 := by omega
    simp only [show ¬i < 8 * 8 from h,ite_false,h',decide_true,Bool.true_and,show i < 16*8 by omega, BitVec.add_assoc]
    change (s.mem (a + (BitVec.ofNat 64 8 + BitVec.ofNat 64 ((i-64)/8)))).getLsbD ((i-64)%8) = _
    rw [← BitVec.ofNat_add,eqDiv,eqMod]

private theorem noOverlap (s : Arm.ArmState) (room : 16 ≤ (spOf s).toNat) (fits : (spOf s).toNat + 16 ≤ 2^64)
    (i j : Nat) (hi : i < 16) (hj : j < 16) :
    spOf s + BitVec.ofNat 64 i ≠ spOf s - 16#64 + BitVec.ofNat 64 j := by
  intro he
  have h := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show j < 2^64 by omega)] at h
  omega

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: Backend.ProbeOff.leafLines 0 body
  relocs : bin.relocs = []
  traps : bin.traps = []

/-- Match the actual SP-relative load pair and fixed frame record, not a proof of the
FP-relative legalization's bytes. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: Backend.ProbeOff.leafLines 0 body then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a,l,b,hb,h,hc.1,hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_incoming_pair {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State} {pair : BitVec 128}
    (entry : AbiEntry a.bin base ra s) (room : StackRoom 16 s) (stack : incoming s pair)
    (entered : ClifEntry f (args s pair) cs) (memory : MemAgree cs.mem s) (privateFrame : FramePrivate cs.mem s)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    ∃ n, let final := runX (ArmStepX X H fa) n s
      Clif.runLoop env p (fuel+1) cs = .returned [Width.w128.read 0 final] cs.mem.leave ∧
      ArmRet ra s final ∧ MemAgree cs.mem.leave final := by
  obtain ⟨n,ret,u,_,_,_,untouched,hlo,hhi,hmem⟩ := Backend.ProbeOff.leaf_run_wide_effect (X := X) (H := H)
    (postLo := fun t => Arm.read_mem_bytes 8 (spOf s) t)
    (postHi := fun t => Arm.read_mem_bytes 8 (spOf s + 8#64) t) (postMem := (·.mem))
    a.layout a.shape entry room.1 (by decide) bodyLines (pairSteps s)
  have fits : (spOf s).toNat + 16 ≤ 2^64 := by
    simpa [spOf, spv, Clif.Ty.bytes, Clif.Ty.width] using stack.fits
  have emL : Arm.read_mem_bytes 8 (spOf s) u = Arm.read_mem_bytes 8 (spOf s) s :=
    read_mem_bytes_congr _ _ fun i hi => untouched _ (fun j hj => noOverlap s room.1 fits i j (by omega) hj)
  have emH : Arm.read_mem_bytes 8 (spOf s + 8#64) u = Arm.read_mem_bytes 8 (spOf s + 8#64) s := by
    apply read_mem_bytes_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact untouched _ (fun j hj => noOverlap s room.1 fits (8+i) j (by omega) hj)
  have st : Arm.read_mem_bytes 16 (spOf s) s = pair := by
    simpa [spOf, spv, Clif.Ty.bytes, Clif.Ty.width, BitVec.setWidth_eq] using stack.bytes
  refine ⟨n,?_,ret,?_⟩
  · have hret : Width.w128.read 0 (runX (ArmStepX X H fa) n s) = ⟨.i128,pair⟩ := by
      change (⟨.i128,xreg 1 (runX (ArmStepX X H fa) n s) ++ xreg 0 (runX (ArmStepX X H fa) n s)⟩ : Clif.Val) = _
      rw [hlo,hhi,emL,emH,readPair,st]
    rw [hret]
    exact a.source.run entered env p fuel
  · intro addr val hv hb
    simp only [Clif.Mem.leave_valid,Clif.Mem.leave_bytes] at hv hb
    have hm := untouched (BitVec.ofNat 64 addr) (privateFrame addr hv)
    simpa only [Arm.read_mem,Arm.read_store,hmem,hm] using memory addr val hv hb

end E2E.I128IncomingPair
