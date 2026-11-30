import FV.E2E.I128BranchSource
import FV.E2E.I128CondConsumers

namespace E2E.I128BranchLeaf
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

private def movResult (x : BitVec 8) : Insn := movWZ 0 x.toNat
private def compareBranch (dest : Lbl) : Insn := .cbz true true (.x 5) dest

def code (entry fall taken : Lbl) (no yes : BitVec 8) : List Line :=
  [.label entry, .ins (orr 5), .ins (compareBranch taken), .label fall, .ins (movResult no), .ins .ret,
    .label taken, .ins (movResult yes), .ins .ret]

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  fall : Lbl
  taken : Lbl
  bin : FnBin
  labels : Std.HashMap Lbl Nat
  layout : fa.layout = .ok bin
  offsets : labelOffsets fa.lines = .ok labels
  takenLabel : taken ≠ .skip
  takenOffset : labels[taken]? = some 16
  shape : fa.lines.toList = code entry fall taken source.exitNo.bits source.exitYes.bits
  relocs : bin.relocs = []
  traps : bin.traps = []

/-- Validate both target bodies and the actual displacement. Source block numbering and
machine label naming need not match (the stock emitter reorders labels). -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let [.label l, _, _, .label fall, _, _, .label taken, _, _] := fa.lines.toList | none
  if h : fa.lines.toList = code l fall taken a.exitNo.bits a.exitYes.bits then
    match hb : fa.layout, hm : labelOffsets fa.lines with
    | .ok b, .ok m =>
      if hc : taken ≠ .skip ∧ m[taken]? = some 16 ∧ b.relocs = [] ∧ b.traps = [] then
        some ⟨a,l,fall,taken,b,m,hb,hm,hc.1,hc.2.1,h,hc.2.2.1,hc.2.2.2⟩
      else none
    | _, _ => none
  else none

private theorem checkedStep {f : Clif.Function} {fa : FnAsm} (a : Checked f fa) {X : ExtSem} {H : ArmHooks}
    {base : BitVec 64} {u v : Arm.ArmState} {j : Nat} {i : Insn}
    (fit : 4 * a.bin.words.size ≤ 2^64) (line : fa.lines.toList[j]? = some (.ins i)) (hook : i.hooked = false)
    (pc : Arm.r .PC u = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (prog : u.program = a.bin.program base) (err : Arm.r .ERR u = .None)
    (steps : StepsOk ⟨lineOffset fa.lines.toList j,(a.labels[·]?)⟩ [.ins i] u v) : ArmStepX X H fa u = v := by
  obtain ⟨i₁, enc₁, exec₁⟩ := armStepX_ins (X := X) (H := H) a.layout a.offsets fit line hook prog pc err
  obtain ⟨i₂, enc₂, _, _, _, hv⟩ := steps
  rw [enc₁] at enc₂
  cases enc₂
  exact exec₁.trans hv.symm

private def cbnzI : Arm.ArmInst := .BR (.Compare_branch {sf := 1,op := 1,imm19 := 3,Rt := 5})

private theorem cbnz_encode (m : Std.HashMap Lbl Nat) (l : Lbl) (hn : l ≠ .skip) (h : m[l]? = some 16) :
    (compareBranch l).toArmInst ⟨4,(m[·]?)⟩ = .ok cbnzI := by
  cases l <;> simp_all [compareBranch, cbnzI, Insn.toArmInst, Insn.armFields, Reg.encZR, Env.pcRel,
    Env.rel, b1, Arm.ArmInst.norm, Env.target, bind, Except.bind] <;> rfl

private theorem cbnz_exec (s : Arm.ArmState) : Arm.exec_inst cbnzI s =
    Arm.w .PC (Arm.r .PC s + (if Clif.Sem.truthy (xreg 5 s) then 12#64 else 4#64)) s := by
  simp [cbnzI, Arm.exec_inst, Arm.BR.exec_compare_branch, Arm.BR.Compare_branch_inst.condition_holds,
    Arm.BR.Compare_branch_inst.branch_taken_pc, Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc,
    xreg, Arm.BitVec.width, Clif.Sem.truthy, bne, beq_iff_eq] <;> split <;> simp_all

private theorem pcOnly (s : Arm.ArmState) (pc : BitVec 64) : Keeps s (Arm.w .PC pc s) :=
  ⟨Arm.ArmState.mem_w_eq_mem _ _ _, fun _ hn _ _ => Arm.r_of_w_different hn⟩

private theorem Checked.run {f : Clif.Function} {fa : FnAsm} (a : Checked f fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry a.bin base ra s) :
    let final := runX (ArmStepX X H fa) 4 s
    ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ Width.w8.read 0 final = a.source.result s := by
  dsimp only
  have fit : 4 * a.bin.words.size ≤ 2^64 := by have := entry.fits; omega
  let v := xreg 0 s ||| xreg 1 s
  let u := put 5 v s
  have h0l : fa.lines.toList[1]? = some (.ins (orr 5)) := by simp [a.shape, code]
  have h0o : lineOffset fa.lines.toList 1 = 0 := by simp [a.shape, code, lineOffset, Line.size]
  have h0S : StepsOk ⟨lineOffset fa.lines.toList 1,(a.labels[·]?)⟩ [.ins (orr 5)] s u := by
    rw [h0o]; exact orr_steps ..
  have h0 : ArmStepX X H fa s = u := checkedStep a fit h0l rfl (by simpa [h0o] using entry.pc)
    entry.program entry.err h0S
  have uErr := h0S.err.1.trans entry.err
  have uProg := h0S.err.2.trans entry.program
  have uPc : Arm.r .PC u = base + 4#64 := by rw [h0S.pc,entry.pc]; rfl
  have h1l : fa.lines.toList[2]? = some (.ins (compareBranch a.taken)) := by simp [a.shape,code]
  have h1o : lineOffset fa.lines.toList 2 = 4 := by simp [a.shape,code,lineOffset,Line.size]
  obtain ⟨i, enc, exec⟩ := armStepX_ins (X := X) (H := H) a.layout a.offsets fit h1l rfl uProg
    (by simpa [h1o] using uPc) uErr
  have enc' : (compareBranch a.taken).toArmInst ⟨lineOffset fa.lines.toList 2,(a.labels[·]?)⟩ = .ok cbnzI := by
    rw [h1o]; exact cbnz_encode _ _ a.takenLabel a.takenOffset
  rw [enc] at enc'; cases enc'
  let test := branchTest s
  let pc := base + (if test then 16#64 else 8#64)
  let w := Arm.w .PC pc u
  have uv : xreg 5 u = v := put_same 5 v s
  have hTest : Clif.Sem.truthy (xreg 5 u) = test := by rw [uv]; exact pair_truth _ _
  have h1 : ArmStepX X H fa u = w := by
    rw [exec, cbnz_exec, hTest, uPc]
    change Arm.w .PC (base + 4#64 + (if test then 12#64 else 4#64)) u = Arm.w .PC pc u
    dsimp only [pc]
    cases test <;> rw [BitVec.add_assoc] <;> rfl
  have wErr : Arm.r .ERR w = .None := (Arm.r_of_w_different (by decide : Arm.StateField.ERR ≠ .PC)).trans uErr
  have wProg : w.program = a.bin.program base := Arm.w_program.trans uProg
  let j := if test then 7 else 4
  let bits := if test then a.source.exitYes.bits else a.source.exitNo.bits
  have hm : fa.lines.toList[j]? = some (.ins (movResult bits)) := by
    dsimp only [j,bits]
    cases test <;> simp [a.shape,code]
  have hret : fa.lines.toList[j+1]? = some (.ins .ret) := by
    dsimp only [j]
    cases test <;> simp [a.shape,code]
  have wPc : Arm.r .PC w = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j) := by
    rw [show Arm.r .PC w = pc from Arm.r_of_w_same]
    dsimp only [pc,j]
    cases test <;> simp [a.shape,code,lineOffset,Line.size]
  let t := put 0 (BitVec.ofNat 64 bits.toNat) w
  have h2S : StepsOk ⟨lineOffset fa.lines.toList j,(a.labels[·]?)⟩ [.ins (movResult bits)] w t :=
    movWZ_steps _ _ _ _ (by have := bits.isLt; omega)
  have h2 : ArmStepX X H fa w = t := checkedStep a fit hm rfl wPc wProg wErr h2S
  have tPc : Arm.r .PC t = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (j+1)) := by
    rw [h2S.pc, wPc, lineOffset_succ _ _ _ hm, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  obtain ⟨i,eRet,sRet⟩ := armStepX_ins (X := X) (H := H) a.layout a.offsets fit hret rfl (h2S.err.2.trans wProg)
    tPc (h2S.err.1.trans wErr)
  obtain ⟨ri,he,hExec⟩ := exec_ret ⟨lineOffset fa.lines.toList (j+1),(a.labels[·]?)⟩ t
  rw [eRet] at he; cases he
  have final : runX (ArmStepX X H fa) 4 s = Arm.w .PC (xreg 30 t) t := by
    simp only [runX,h0,h1,h2,sRet,hExec]
  have keep := (((put_keeps 5 v s).trans (pcOnly u pc)).trans (put_keeps 0 (BitVec.ofNat 64 bits.toNat) w)).abi
  rw [final]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [Arm.r_of_w_same]; exact keep.lr.trans entry.lr
  · rw [Arm.r_of_w_different (by decide : Arm.StateField.ERR ≠ .PC)]; exact h2S.err.1.trans wErr
  · change Arm.r (.GPR 31#5) (Arm.w .PC (xreg 30 t) t) = Arm.r (.GPR 31#5) s
    rw [Arm.r_of_w_different (by decide : Arm.StateField.GPR 31#5 ≠ .PC)]; exact keep.sp
  · intro n hn
    simpa only [xreg, Arm.r_of_w_different (by simp : Arm.StateField.GPR (BitVec.ofNat 5 n) ≠ .PC)] using keep.savedX n hn
  · intro n lo hi
    simpa only [Arm.r_of_w_different (by simp : Arm.StateField.SFP (BitVec.ofNat 5 n) ≠ .PC)] using keep.savedV n lo hi
  · simpa only [Arm.ArmState.mem_w_eq_mem] using keep.mem
  · rw [Arm.w_program,h2S.err.2,Arm.w_program,h0S.err.2]
  · rw [Width.read_pc]
    change (⟨.i8,(xreg 0 t).setWidth 8⟩ : Clif.Val) = ⟨.i8,bits⟩
    rw [show xreg 0 t = BitVec.ofNat 64 bits.toNat from put_same 0 _ w,
      BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem backend_correct_i128_branch_leaf {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (args s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) 4 s
    Clif.runLoop env p (fuel + 3) cs = .returned [Width.w8.read 0 final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret,mem,program,he⟩ := a.run (X := X) (H := H) entry
  rw [he]
  refine ⟨a.source.run entered env p fuel,ret,mem,program,?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128BranchLeaf
