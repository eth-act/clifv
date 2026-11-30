import FV.E2E.I128FloatSelectSource
import FV.E2E.I128SelectArm

namespace E2E.I128FloatSelect
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

private def FloatWidth.ftype : FloatWidth → BitVec 2 | .single => 0 | .double => 1
private def FloatWidth.cmp (w : FloatWidth) (s : Arm.ArmState) : IEEE.Cmp :=
  match w with
  | .single => IEEE.compare .b32 (Arm.read_sfp 32 0#5 s) (Arm.read_sfp 32 0#5 s)
  | .double => IEEE.compare .b64 (Arm.read_sfp 64 0#5 s) (Arm.read_sfp 64 0#5 s)

private def fcmpInsn (w : FloatWidth) : Insn := .fpuCmp w.size (.v 0) (.v 0)
private def fselInsn (w : FloatWidth) (c : Cond) : Insn := .fpuCSel w.size (.v 0) (.v 0) (.v 1) c

def Kind.code : Kind → List Line
  | .fcmp w => [.ins (fcmpInsn w)] ++ pairSelect Registers.arguments .eq
  | .icmp w cc k => (I128Select.Predicate.immediate cc k).code .w128 .w64 ++ [.ins (fselInsn w (cond cc))]

private theorem fcmp_steps (e : Env) (s : Arm.ArmState) (w : FloatWidth) :
    ∃ t, StepsOk e [.ins (fcmpInsn w)] s t ∧ Keeps s t ∧
      (∀ r : Gpr, xreg r.val t = xreg r.val s) ∧ Arm.ConditionHolds Cond.eq.bits t = w.equal s := by
  let cmp := w.cmp s
  let p := fcmpFlags cmp
  let t := withFlags s p
  let a : Arm.ArmInst := .DPSFP (.FP_compare
    { M := 0, S := 0, ftype := w.ftype, Rm := 0, op := 0, Rn := 0, opcode2 := 0 })
  have h : StepsOk e [.ins (fcmpInsn w)] s t := by
    apply ins_flags (a := a)
    · cases w <;> rfl
    · have hey : Arm.r .PC (Arm.write_pstate p s) = Arm.r .PC s := by
        simp [Arm.write_pstate, Arm.r_of_w_different]
      have hx : Arm.exec_inst a s =
          Arm.w .PC (Arm.r .PC (Arm.write_pstate p s) + 4#64) (Arm.write_pstate p s) := by
        cases w <;> simp [a, Arm.exec_inst, Arm.DPSFP.exec_fp_compare, Arm.DPSFP.fpFmt,
          FloatWidth.ftype, FloatWidth.cmp, FloatWidth.bits, FloatWidth.ty, Clif.Ty.width,
          cmp, p, fcmpFlags, Arm.read_pc, Arm.write_pc, Arm.BitVec.lsb] <;> rfl
      rw [hx, hey]
      exact flags_pc s p
  refine ⟨t,h,keeps_flags s p,flags_reg s p,?_⟩
  have hc : condOn Cond.eq.bits p = w.equal s := by
    have hp : w.equal s = Clif.FSem.condHolds .eq cmp := by cases w <;> rfl
    rw [hp]
    change condOn Cond.eq.bits (fcmpFlags cmp) = Clif.FSem.condHolds .eq cmp
    cases cmp <;> rfl
  exact (conditionHolds_write_pstate Cond.eq.bits p _).trans hc

private theorem fsel_steps (e : Env) (s : Arm.ArmState) (w : FloatWidth) (c : Cond) :
    ∃ t, StepsOk e [.ins (fselInsn w c)] s t ∧ KeepsAbi s t ∧
      w.bits 0#5 t = if Arm.ConditionHolds c.bits s then w.bits 0#5 s else w.bits 1#5 s := by
  let a : Arm.ArmInst := .DPSFP (.FP_conditional_select
    { M := 0, S := 0, ftype := w.ftype, Rm := 1, cond := c.bits, Rn := 0, Rd := 0 })
  let v := if Arm.ConditionHolds c.bits s then w.bits 0#5 s else w.bits 1#5 s
  let t := nextPC s (Arm.w (.SFP 0#5) (v.setWidth 128) s)
  have enc : (fselInsn w c).toArmInst e = .ok a := by cases w <;> rfl
  have hexec : Arm.exec_inst a s = t := by
    cases w <;> simp [a, Arm.exec_inst, Arm.DPSFP.exec_fp_conditional_select, Arm.DPSFP.fp_write_result,
      FloatWidth.ftype, FloatWidth.bits, FloatWidth.ty, Clif.Ty.width, v, t, nextPC, Arm.read_pc,
      Arm.write_pc, Arm.write_sfp, Arm.r_of_w_different]
  refine ⟨t, stepsOne enc hexec (by simp [t,nextPC,Arm.r_of_w_same])
    (by simp [t,nextPC,Arm.r_of_w_different]), ⟨?_,?_,?_,?_,?_⟩, ?_⟩
  · simp [t,nextPC,Arm.ArmState.mem_w_eq_mem]
  · simp [t,nextPC,xreg,Arm.r_of_w_different]
  · change Arm.r (.GPR 31#5) t = Arm.r (.GPR 31#5) s
    simp [t,nextPC,Arm.r_of_w_different]
  · intro n _
    simp [t,nextPC,xreg,Arm.r_of_w_different]
  · intro n hn hn'
    have h : BitVec.ofNat 5 n ≠ 0#5 := by
      intro he
      have h := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod, Nat.mod_eq_of_lt (show n < 32 by omega)] at h
      omega
    simp [t,nextPC,Arm.r_of_w_different,h]
  · have hw : w.ty.width ≤ 128 := by cases w <;> decide
    change w.bits 0#5 t = v
    simp [t,nextPC,FloatWidth.bits,Arm.read_sfp,Arm.r_of_w_different,Arm.r_of_w_same,
      BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]

private theorem kinds_pc (k : Kind) (s : Arm.ArmState) (pc : BitVec 64) :
    k.readOut (Arm.w .PC pc s) = k.readOut s := by
  cases k with
  | fcmp w => exact Width.read_pc ..
  | icmp w cc k => simp [Kind.readOut, FloatWidth.read, FloatWidth.bits, Arm.read_sfp, Arm.r_of_w_different]

private theorem codeLines (k : Kind) : ∀ ln ∈ k.code, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  cases k with
  | fcmp w =>
    simp only [Kind.code, pairSelect, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  | icmp w cc k =>
    rcases List.mem_append.mp h with hf | hs
    · exact I128Select.predicate_lines (.immediate cc k) .w128 .w64 ln hf
    · simp only [List.mem_singleton] at hs
      subst ln
      exact ⟨_,_,rfl,rfl⟩

private theorem codeSteps (e : Env) (s : Arm.ArmState) (k : Kind) (ok : k.valid) :
    ∃ t, StepsOk e k.code s t ∧ KeepsAbi s t ∧ k.readOut t = k.result s := by
  cases k with
  | fcmp w =>
    obtain ⟨u, hu, hku, huRegs, huCond⟩ := fcmp_steps e s w
    obtain ⟨t, ht, hkt, hv⟩ := pairSelect_steps {e with pc := e.pc+4} u Registers.arguments .eq (by decide) (by decide)
    rw [huCond,huRegs Registers.arguments.xl,huRegs Registers.arguments.xh,huRegs Registers.arguments.yl,
      huRegs Registers.arguments.yh] at hv
    exact ⟨t,StepsOk.append hu ht,hku.abi.trans hkt.abi,congrArg (fun v => (⟨.i128,v⟩ : Clif.Val)) hv⟩
  | icmp w cc k =>
    let p := I128Select.Predicate.immediate cc k
    obtain ⟨u,hu,hku,hc⟩ := I128Select.wide_cmp_keep e s .w64 cc k ok
    obtain ⟨t,ht,hkt,hv⟩ := fsel_steps {e with pc := e.pc + 4 * (p.code .w128 .w64).length} u w (cond cc)
    have hfp (n : BitVec 5) : w.bits n u = w.bits n s := by
      exact congrArg (BitVec.setWidth w.ty.width) (hku.2 (.SFP n) (by simp) (by simp) (by rintro ⟨_,he⟩; cases he))
    rw [hc,hfp,hfp] at hv
    exact ⟨t,StepsOk.append hu ht,hku.abi.trans hkt,congrArg (fun v => (⟨w.ty,v⟩ : Clif.Val)) hv⟩

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (source.kind.code ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

/-- Both admitted forms use ordinary `select`, not `select_spectre_guard`. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (a.kind.code ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a,l,b,hb,h,hc.1,hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_float_select {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (a.source.kind.args s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) (a.source.kind.code.length + 1) s
    Clif.runLoop env p (fuel + a.source.kind.fuel) cs = .returned [a.source.kind.readOut final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret,mem,program,he⟩ := leaf_run_abi (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (codeLines a.source.kind) (fun e => codeSteps e s a.source.kind a.source.valid)
    (good := fun t => a.source.kind.readOut t = a.source.kind.result s)
    (fun _ h => by rw [kinds_pc]; exact h)
  rw [he]
  refine ⟨a.source.run entered env p fuel,ret,mem,program,?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128FloatSelect
