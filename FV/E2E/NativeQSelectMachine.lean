import FV.Backend.Proof.NativeQSelect
import FV.E2E.RegLevelMachine
import FV.E2E.RegLevelGoodX

namespace Backend.Proof

open Backend

set_option autoImplicit false

private theorem select_unhooked_step {X : ExtSem} {H : ArmHooks} {fa : FnAsm} {bin : FnBin}
    {lm : Std.HashMap Lbl Nat} {base : BitVec 64} {s : Arm.ArmState} {j : Nat} {i : Insn}
    (hl : fa.layout = .ok bin) (hm : labelOffsets fa.lines = .ok lm)
    (hfit : 4 * bin.words.size ≤ 2 ^ 64)
    (hj : fa.lines.toList[j]? = some (.ins i)) (hi : i.hooked = false)
    (hprog : s.program = bin.program base)
    (hpc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (herr : Arm.r .ERR s = .None) : ArmStepX X H fa s = Arm.stepi s := by
  obtain ⟨a, ha, hx⟩ := armStepX_ins (X := X) (H := H) hl hm hfit hj hi hprog hpc herr
  have hs := FnAsm.stepi_eq_sem hl hm hj (by have := (FnAsm.layout_size hl).1; omega) hprog hpc herr
  simp [Insn.sem, ha, Functor.map, Except.map] at hs
  exact hx.trans hs

/-- At every address in the laid-out select, the register-level hook dispatcher
executes the encoded instruction, not an external call or symbol hook. -/
theorem execQSelect_layout_hooked {X : ExtSem} {H : ArmHooks} {fa : FnAsm} {bin : FnBin}
    {labels : Std.HashMap Lbl Nat} {base : BitVec 64} {s : Arm.ArmState}
    {j k d n m : Nat} {cond : Cond}
    (h : fa.layout = .ok bin) (hl : labelOffsets fa.lines = .ok labels)
    (hsz : 4 * bin.words.size ≤ 2 ^ 64) (hprog : s.program = bin.program base)
    (hpc : Arm.read_pc s = base + BitVec.ofNat 64 (4 * k)) (herr : Arm.r .ERR s = .None)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31)
    (ha : fa.lines.toList[j]? = some (.ins (.bcondRel cond 12)))
    (hb : fa.lines.toList[j + 1]? = some (.ins (.fpuMove128 (.v d) (.v m))))
    (hc : fa.lines.toList[j + 2]? = some (.ins (.b .skip)))
    (he : fa.lines.toList[j + 3]? = some (.ins (.fpuMove128 (.v d) (.v n))))
    (oa : lineOffset fa.lines.toList j = 4 * k)
    (ob : lineOffset fa.lines.toList (j + 1) = 4 * (k + 1))
    (oc : lineOffset fa.lines.toList (j + 2) = 4 * (k + 2))
    (oe : lineOffset fa.lines.toList (j + 3) = 4 * (k + 3)) :
    execQSelect ⟨4 * k, (labels[·]?)⟩ d n m cond s =
      some (iterN (ArmStepX X H fa) (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
  refine execQSelect_layout_step h hl hsz hprog hpc herr hd hn hm ha hb hc he oa ob oc oe _ ?_
  intro u hpu heu hpos
  have hp := hpu.trans hprog
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos
  rcases hpos with hp0 | hp1 | hp2 | hp3
  · exact select_unhooked_step h hl hsz ha rfl hp (by rw [oa]; exact hp0.trans hpc) heu
  · apply select_unhooked_step h hl hsz hb rfl hp _ heu
    rw [ob]
    exact hp1.trans (by simp only [hpc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 1) = 4 by decide])
  · apply select_unhooked_step h hl hsz hc rfl hp _ heu
    rw [oc]
    exact hp2.trans (by simp only [hpc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 2) = 8 by decide])
  · apply select_unhooked_step h hl hsz he rfl hp _ heu
    rw [oe]
    exact hp3.trans (by simp only [hpc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 3) = 12 by decide])

/-- The relaxed emitter slice supplies all four hook-dispatch positions and
the next line's PC, with no independent offset premises. -/
theorem execQSelect_emitted_hooked {X : ExtSem} {H : ArmHooks} {fa : FnAsm} {bin : FnBin}
    {labels : Std.HashMap Lbl Nat} {base : BitVec 64} {s : Arm.ArmState}
    {j d n m : Nat} {cond : Cond} {ctx : FnCtx} {ps ps' : PState}
    {lines suffix : List Line} {far : Lbl → Bool}
    (h : fa.layout = .ok bin) (hl : labelOffsets fa.lines = .ok labels)
    (hsz : 4 * bin.words.size ≤ 2 ^ 64) (hprog : s.program = bin.program base)
    (hpc : Arm.read_pc s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (herr : Arm.r .ERR s = .None) (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31)
    (hemit : (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps = .ok (lines, ps'))
    (hslice : fa.lines.toList.drop j = relaxLines far lines ++ suffix) :
    let t := iterN (ArmStepX X H fa) (if Arm.ConditionHolds cond.bits s then 2 else 3) s
    execQSelect ⟨lineOffset fa.lines.toList j, (labels[·]?)⟩ d n m cond s = some t ∧
      Arm.read_pc t = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (j + lines.length)) := by
  dsimp only
  have hs := hslice
  rw [(qSelect_emission_stable hemit).1 far] at hs
  have hform : (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps =
      .ok ([.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v d) (.v m)), .ins (.b .skip),
        .ins (.fpuMove128 (.v d) (.v n))], ps) := rfl
  have hlines := congrArg Prod.fst (Except.ok.inj (hemit.symm.trans hform))
  dsimp only at hlines
  subst lines
  have ha : fa.lines.toList[j]? = some (.ins (.bcondRel cond 12)) := by
    have e := congrArg (·[0]?) hs
    simpa [List.getElem?_drop] using e
  have hb : fa.lines.toList[j + 1]? = some (.ins (.fpuMove128 (.v d) (.v m))) := by
    have e := congrArg (·[1]?) hs
    simpa [List.getElem?_drop] using e
  have hc : fa.lines.toList[j + 2]? = some (.ins (.b .skip)) := by
    have e := congrArg (·[2]?) hs
    simpa [List.getElem?_drop] using e
  have he : fa.lines.toList[j + 3]? = some (.ins (.fpuMove128 (.v d) (.v n))) := by
    have e := congrArg (·[3]?) hs
    simpa [List.getElem?_drop] using e
  obtain ⟨hm4, _⟩ := FnAsm.layout_word h hl ha rfl
  let k := lineOffset fa.lines.toList j / 4
  have oa : lineOffset fa.lines.toList j = 4 * k := by dsimp [k]; omega
  have o1 : lineOffset fa.lines.toList (j + 1) = 4 * (k + 1) := by
    rw [lineOffset_succ _ _ _ ha, oa]; simp [Line.size, Nat.mul_add]
  have o2 : lineOffset fa.lines.toList (j + 2) = 4 * (k + 2) := by
    rw [show j + 2 = (j + 1) + 1 from rfl, lineOffset_succ _ _ _ hb, o1]
    simp only [Line.size]; omega
  have o3 : lineOffset fa.lines.toList (j + 3) = 4 * (k + 3) := by
    rw [show j + 3 = (j + 2) + 1 from rfl, lineOffset_succ _ _ _ hc, o2]
    simp only [Line.size]; omega
  have o4 : lineOffset fa.lines.toList (j + 4) = 4 * k + 16 := by
    rw [show j + 4 = (j + 3) + 1 from rfl, lineOffset_succ _ _ _ he, o3]
    simp only [Line.size]; omega
  have hr : execQSelect ⟨lineOffset fa.lines.toList j, (labels[·]?)⟩ d n m cond s =
      some (iterN (ArmStepX X H fa) (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
    rw [oa]
    exact execQSelect_layout_hooked h hl hsz hprog (by simpa only [oa] using hpc) herr hd hn hm
      ha hb hc he oa o1 o2 o3
  refine ⟨hr, ?_⟩
  rw [execQSelect_ok _ _ _ _ hd hn hm] at hr
  rw [← Option.some.inj hr]
  simp only [Arm.read_pc, Arm.r_of_w_same, List.length_cons, List.length_nil]
  rw [show Arm.r .PC s = _ from hpc, oa, o4, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- Transfer the checked operand simulation to the hooked machine at its exact continuation. -/
theorem os_qSelect_emitted_hooked {F : BitVec 64 → Prop} {X : ExtSem} {H : ArmHooks}
    {fa : FnAsm} {bin : FnBin} {labels : Std.HashMap Lbl Nat} {base : BitVec 64}
    {j d n m : Nat} {cond : Cond} {c : CheckCtx} {wh : String} {ops : Array Operand}
    {regs : Array Reg} {i' : MInst} {s w w' : Arm.ArmState} {outs : List CV}
    {ctx : FnCtx} {ps ps' : PState} {lines suffix : List Line} {far : Lbl → Bool}
    (h : fa.layout = .ok bin) (hl : labelOffsets fa.lines = .ok labels)
    (hsz : 4 * bin.words.size ≤ 2 ^ 64) (hprog : s.program = bin.program base)
    (hpc : Arm.read_pc s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (herr : Arm.r .ERR s = .None) (halign : Arm.CheckSPAlignment s)
    (hemit : i'.lines ctx ps = .ok (lines, ps'))
    (hslice : fa.lines.toList.drop j = relaxLines far lines ++ suffix)
    (hops : (MInst.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond).operands = .ok ops)
    (hst : c.checkStatic wh ops (regs.map .reg) [] = .ok ())
    (hasg : (MInst.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond).assign regs = .ok i')
    (hw : SameWorld F s w)
    (hsem : qSelectSem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond)
      (useVals ops regs s) w = some (outs, w', .next)) :
    let t := iterN (ArmStepX X H fa) (if Arm.ConditionHolds cond.bits s then 2 else 3) s
    Arm.read_pc t = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (j + lines.length)) ∧
    SameWorld F t w' ∧ FrameKeep F s t ∧
      (∀ p ∈ defRegs ops regs outs, regVal t p.1.2 = p.2) ∧
      (∀ r, r.allocatable = true → (∀ p ∈ (ops.zip regs).toList, p.1.isDef = true → p.2 ≠ r) →
        regVal t r = regVal s r) := by
  dsimp only
  have post := os_qSelect_emitted h hl hsz hprog hpc herr halign hemit hslice hops hst hasg hw hsem
  have hops' : ops = #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .float, .use, .early, .reg⟩,
      ⟨m, .float, .use, .early, .reg⟩] := Except.ok.inj hops.symm
  subst ops
  have ha := allocOk_of_checkStatic hst
  obtain ⟨rd, rn, rm, rfl⟩ := regs3 ha.size
  have hf := ha.fits
  simp [RegFits] at hf
  obtain ⟨⟨D, rfl, hD⟩, ⟨N, rfl, hN⟩, ⟨M, rfl, hM⟩⟩ := hf
  have hassign : i' = .vecCSel (.v D) (.v N) (.v M) cond := (Except.ok.inj hasg).symm
  subst i'
  obtain ⟨hh, hc⟩ := execQSelect_emitted_hooked (X := X) (H := H) h hl hsz hprog hpc herr
    (by omega : D ≤ 31) (by omega : N ≤ 31) (by omega : M ≤ 31) hemit hslice
  have hr := execQSelect_emitted_run h hl hsz hprog hpc herr (by omega : D ≤ 31)
    (by omega : N ≤ 31) (by omega : M ≤ 31) hemit
    (by simpa only [(qSelect_emission_stable hemit).1 far] using hslice)
  exact ⟨hc, Option.some.inj (hr.symm.trans hh) ▸ post⟩

/-- Every instruction in the Q-select diamond is unhooked and has no memory
reads. A successor immediately after any diamond instruction is a valid
next PC, including the two branch targets. -/
theorem RL.goodX_qSelect_line {R : RL} (hR : R.Wf) {u : Arm.ArmState}
    {j k : Nat} {x y : Insn} {cond : Cond} {d n m : Nat}
    (hx : x ∈ [Insn.bcondRel cond 12, .fpuMove128 (.v d) (.v m),
      .b .skip, .fpuMove128 (.v d) (.v n)])
    (hy : y ∈ [Insn.bcondRel cond 12, .fpuMove128 (.v d) (.v m),
      .b .skip, .fpuMove128 (.v d) (.v n)])
    (hj : R.L[j]? = some (.ins x)) (hk : R.L[k]? = some (.ins y))
    (hpc : Arm.r .PC u = R.pcOf j)
    (hn : Arm.r .PC (R.step u) = R.pcOf (k + 1))
    (hg : R.Good u) (herr : Arm.r .ERR u = .None)
    (hp : u.program = R.fb.program R.base) : R.GoodX u := by
  have hn' : R.NextOk u (R.step u) := RL.nextOk_succ hk (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> rfl) hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact RL.goodX_ofIns hR hj hpc rfl rfl hg herr hp hn' (RL.readsAt_noLoad hR hj hpc rfl)

end Backend.Proof
