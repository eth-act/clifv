import FV.E2E.I128Cmp
import FV.Backend.Proof.RefinesInsts2

namespace E2E.I128CmpImm
open Backend Backend.Proof E2E.I128Cmp

structure Consts where
  lo : BitVec 64
  hi : BitVec 64
  y : BitVec 64

def Consts.small (a : Consts) : Prop := a.lo.toNat < 65536 ∧ a.hi.toNat < 65536 ∧ a.y.toNat < 65536
instance (a : Consts) : Decidable a.small := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Consts.result (a : Consts) (cc : Clif.IntCC) : Clif.Val :=
  ⟨.i8, Clif.Sem.bool8 (Clif.Sem.intcc cc (a.hi ++ a.lo) (a.y.signExtend 128))⟩

private def clifBody (a : Consts) (cc : Clif.IntCC) (lo hi x rhs y dst : Clif.ValueId) : List Clif.Stmt :=
  [⟨[lo], .iconst .i64 a.lo⟩, ⟨[hi], .iconst .i64 a.hi⟩, ⟨[x], .iconcat .i64 lo hi⟩,
   ⟨[rhs], .iconst .i64 a.y⟩, ⟨[y], .extend .sextend .i128 rhs⟩, ⟨[dst], .icmp cc .i128 x y⟩]

structure Source (f : Clif.Function) where
  cc : Clif.IntCC
  consts : Consts
  small : consts.small
  block : Clif.Block
  lo : Clif.ValueId
  hi : Clif.ValueId
  x : Clif.ValueId
  rhs : Clif.ValueId
  y : Clif.ValueId
  dst : Clif.ValueId
  distinct : lo ≠ hi ∧ x ≠ rhs ∧ x ≠ y
  blocks : f.blocks = [block]
  params : block.params = []
  body : block.body = clifBody consts cc lo hi x rhs y dst
  ret : block.term = .ret [dst]
  slots : f.slots = []
  signature : f.sig.params = [] ∧ f.sig.returns = [{ ty := .i8 }]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [⟨[lo], .iconst .i64 l⟩, ⟨[hi], .iconst .i64 h⟩, ⟨[x], .iconcat .i64 ..⟩,
      ⟨[rhs], .iconst .i64 r⟩, ⟨[y], .extend .sextend .i128 _⟩, ⟨[dst], .icmp cc .i128 ..⟩] := b.body | none
  let a : Consts := ⟨l, h, r⟩
  if h : a.small ∧ (lo ≠ hi ∧ x ≠ rhs ∧ x ≠ y) ∧ f.blocks = [b] ∧ b.params = [] ∧
      b.body = clifBody a cc lo hi x rhs y dst ∧ b.term = .ret [dst] ∧ f.slots = [] ∧
      f.sig.params = [] ∧ f.sig.returns = [{ ty := .i8 }] then
    let ⟨hsmall, hne, hb, hp, hi', ht, hs, ha, hr⟩ := h
    some ⟨cc, a, hsmall, b, lo, hi, x, rhs, y, dst, hne, hb, hp, hi', ht, hs, ha, hr⟩
  else none

theorem Source.run {f : Clif.Function} (a : Source f)
    {cs : Clif.State} (entered : ClifEntry f [] cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 7) cs = .returned [a.consts.result a.cc] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = Clif.Regs.empty := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i8] := by
    rw [entered.func, a.signature.2]; rfl
  obtain ⟨hne1, hne2, hne3⟩ := a.distinct
  have hmem := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  simp [Clif.runLoop_succ, Clif.step, hbody, a.body, clifBody, Clif.evalInst, Clif.Frame.get,
    Clif.Frame.getAs, regs, Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure, Clif.continueWith,
    Clif.Res.check, Clif.Ty.double?, Clif.Ty.width, hne1, hne2, hne3, Ne.symm hne1, Ne.symm hne2, Ne.symm hne3,
    Clif.Sem.iconcat, Clif.Sem.sextend, Clif.Sem.icmp, hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany,
    Clif.returnValues, hr, Clif.checkTys, Consts.result, hs, hmem, entered.callers] <;> rfl

private def regs : Registers := ⟨4, 5, 6, 7⟩
private def mov (r : Nat) (c : BitVec 64) : Insn := .movWide .movZ true (.x r) ⟨c.toNat, 0⟩
private def asr : Insn := .shiftImm .asr true (.x 7) (.x 6) 63
private def materialize (a : Consts) : List Line := [.ins (mov 4 a.lo), .ins (mov 5 a.hi), .ins (mov 6 a.y), .ins asr]

def code (a : Consts) (cc : Clif.IntCC) : List Line := materialize a ++ body cc regs

private def put (r : Gpr) (v : BitVec 64) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w (.GPR (rn r)) v (nextPC s s)

private theorem keepPut (r : Gpr) (v : BitVec 64) (s : Arm.ArmState) : Keeps s (put r v s) := by
  refine ⟨by simp [put, nextPC, Arm.ArmState.mem_w_eq_mem], fun f hp _ hc => ?_⟩
  have hr : f ≠ .GPR (rn r) := fun e => hc ⟨r, e⟩
  simp [put, nextPC, Arm.r_of_w_different hp, Arm.r_of_w_different hr]

private theorem movRun (env : Env) (r : Gpr) (c : BitVec 64) (small : c.toNat < 65536) (s : Arm.ArmState) :
    StepsOk env [.ins (mov r.val c)] s (put r c s) := by
  obtain ⟨i, enc, exec⟩ := exec_movz env (n := r.val) (c := c.toNat) (by have := r.isLt; omega) small s
  have he : Arm.exec_inst i s = put r c s := by
    rw [exec, BitVec.ofNat_toNat, BitVec.setWidth_eq, put, nextPC, rn, Arm.w_of_w_commute (by simp)]
  exact stepsOne enc he (by simp [put, nextPC, Arm.r_of_w_same, Arm.r_of_w_different])
    (by simp [put, nextPC, Arm.r_of_w_different])

private theorem smallAsr (v : BitVec 64) (h : v.toNat < 65536) : v.sshiftRight 63 = 0 := by
  have hmsb : v.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (by omega)

private theorem asrRun (env : Env) (s : Arm.ArmState) (small : (xreg 6 s).toNat < 65536) :
    StepsOk env [.ins asr] s (put 7 0 s) := by
  let i : Arm.ArmInst := .DPI (.Bitfield { sf := 1, opc := 0, N := 1, immr := 63, imms := 63, Rn := 6, Rd := 7 })
  have he : Arm.exec_inst i s = put 7 0 s := by
    have hExec := exec_bfm64 0#2 (.inl rfl) 63 63 (by decide) (by decide) 6#5 7#5 s
    change Arm.DPI.exec_bitfield (Arm.Bitfield_cls.mk 1#1 0#2 0b100110#6 1#1 63#6 63#6 6#5 7#5) s = _
    rw [hExec]
    have hRead : Arm.read_gpr_zr 64 6#5 s = xreg 6 s := by
      simp [Arm.read_gpr_zr, Arm.read_gpr, xreg]
    rw [hRead, ite_eq_left rfl, bfm_asr _ _ _ (by decide) (by decide), smallAsr _ small]
    simp [put, rn, nextPC, Arm.write_pc, Arm.read_pc, Arm.write_gpr_zr, Arm.write_gpr,
      Arm.r_of_w_different]
    change Arm.w .PC _ (Arm.w (.GPR 7#5) _ s) = Arm.w (.GPR 7#5) _ (Arm.w .PC _ s)
    rw [Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .GPR 7#5)]
  exact stepsOne (a := i) rfl he (by simp [put, nextPC, Arm.r_of_w_same, Arm.r_of_w_different])
    (by simp [put, nextPC, Arm.r_of_w_different])

private theorem extSmall (x : BitVec 64) (h : x.toNat < 65536) : x.signExtend 128 = 0#64 ++ x := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, hmsb, Bool.false_eq_true, ite_false, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2^128), BitVec.toNat_append, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]

private theorem linesOk (a : Consts) (cc : Clif.IntCC) :
    ∀ ln ∈ code a cc, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  simp only [code, materialize, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (h | h | h | h) | h
  all_goals first | (subst ln; exact ⟨_, _, rfl, rfl⟩) | exact bodyLines _ _ _ h

private theorem codeSteps (env : Env) (s : Arm.ArmState) (a : Consts) (small : a.small) (cc : Clif.IntCC) :
    ∃ t, StepsOk env (code a cc) s t ∧ Keeps s t ∧ (xreg 0 t).setWidth 8 = (a.result cc).bits := by
  let u := put 4 a.lo s
  let v := put 5 a.hi u
  let w := put 6 a.y v
  let k := put 7 0 w
  have h1 := movRun env 4 a.lo small.1 s
  have h2 := movRun {env with pc := env.pc + 4} 5 a.hi small.2.1 u
  have h3 := movRun {env with pc := env.pc + 8} 6 a.y small.2.2 v
  have w6 : xreg 6 w = a.y := Arm.r_of_w_same
  have h4 := asrRun {env with pc := env.pc + 12} w (by rw [w6]; exact small.2.2)
  obtain ⟨t, ht, hk, hb⟩ := bodySteps {env with pc := env.pc + 16} k cc regs
  have hp : StepsOk env (materialize a) s k := by
    have h12 := StepsOk.append h1 h2
    have h123 := StepsOk.append h12 h3
    exact StepsOk.append h123 h4
  refine ⟨t, StepsOk.append hp ht, (((keepPut 4 a.lo s).trans (keepPut 5 a.hi u)).trans
    (keepPut 6 a.y v) |>.trans (keepPut 7 0 w)).trans hk, ?_⟩
  have r4 : xreg 4 k = a.lo := by simp (config := {decide := true}) [xreg, k, w, v, u, put, rn, nextPC, Arm.r_of_w_same, Arm.r_of_w_different]
  have r5 : xreg 5 k = a.hi := by simp (config := {decide := true}) [xreg, k, w, v, put, rn, nextPC, Arm.r_of_w_same, Arm.r_of_w_different]
  have r6 : xreg 6 k = a.y := by simpa (config := {decide := true}) [xreg, k, put, rn, nextPC, Arm.r_of_w_different] using w6
  have r7 : xreg 7 k = 0#64 := Arm.r_of_w_same
  change (xreg 0 t).setWidth 8 = Clif.Sem.bool8 (Clif.Sem.intcc cc (xreg 5 k ++ xreg 4 k) (xreg 7 k ++ xreg 6 k)) at hb
  rw [r4, r5, r6, r7, ← extSmall _ small.2.2] at hb
  exact hb

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (code source.consts source.cc ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (code a.consts a.cc ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, b, hb, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_cmp_imm {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f [] cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) 8 s
    Clif.runLoop env p (fuel + 7) cs = .returned [⟨.i8, (xreg 0 final).setWidth 8⟩] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, bits⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (linesOk a.source.consts a.source.cc)
    (fun env => codeSteps env s a.source.consts a.source.small a.source.cc)
    (good := fun t => (xreg 0 t).setWidth 8 = (a.source.consts.result a.source.cc).bits)
    (fun _ h => by simpa only [xreg, Arm.r_of_w_different (by decide : Arm.StateField.GPR 0#5 ≠ .PC)] using h)
  change (runX (ArmStepX X H fa) 8 s).mem = s.mem at mem
  change (runX (ArmStepX X H fa) 8 s).program = s.program at program
  change ArmRet ra s (runX (ArmStepX X H fa) 8 s) at ret
  change (xreg 0 (runX (ArmStepX X H fa) 8 s)).setWidth 8 = (a.source.consts.result a.source.cc).bits at bits
  have value := congrArg (fun b : BitVec 8 => (⟨.i8, b⟩ : Clif.Val)) bits
  change (⟨.i8, (xreg 0 (runX (ArmStepX X H fa) 8 s)).setWidth 8⟩ : Clif.Val) = a.source.consts.result a.source.cc at value
  rw [value]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128CmpImm
