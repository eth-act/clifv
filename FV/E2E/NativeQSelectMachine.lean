import FV.Backend.Proof.NativeQSelect
import FV.E2E.RegLevelMachine
import FV.E2E.RegLevelGoodX
import FV.E2E.RegLevelOp
import FV.E2E.RegLevelOpNA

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

/-- Relate the hooked machine to the instruction-state transition at an
unhooked line; no assumption about the line's control flow is needed. -/
theorem armStepX_of_line_sem {X : ExtSem} {H : ArmHooks} {fa : FnAsm} {bin : FnBin}
    {lm : Std.HashMap Lbl Nat} {base : BitVec 64} {s t : Arm.ArmState} {j : Nat} {i : Insn}
    (hl : fa.layout = .ok bin) (hm : labelOffsets fa.lines = .ok lm)
    (hfit : 4 * bin.words.size ≤ 2 ^ 64)
    (hj : fa.lines.toList[j]? = some (.ins i)) (hi : i.hooked = false)
    (hprog : s.program = bin.program base)
    (hpc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (herr : Arm.r .ERR s = .None)
    (hs : i.sem ⟨lineOffset fa.lines.toList j, (lm[·]?)⟩ s = .ok t) :
    ArmStepX X H fa s = t := by
  rw [select_unhooked_step hl hm hfit hj hi hprog hpc herr]
  have he := FnAsm.stepi_eq_sem hl hm hj (by have := (FnAsm.layout_size hl).1; omega) hprog hpc herr
  rw [hs] at he
  exact Except.ok.inj he.symm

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

/-- Every executed state before the continuation of the four-line diamond is
safe. The untaken path includes the skip branch; the taken path does not. -/
theorem RL.goodX_qSelect_trace {R : RL} (hR : R.Wf) {Y : BitVec 64 → Prop} {s : Arm.ArmState}
    {j d n m : Nat} {cond : Cond}
    (ha : R.L[j]? = some (.ins (.bcondRel cond 12)))
    (hb : R.L[j + 1]? = some (.ins (.fpuMove128 (.v d) (.v m))))
    (hc : R.L[j + 2]? = some (.ins (.b .skip)))
    (he : R.L[j + 3]? = some (.ins (.fpuMove128 (.v d) (.v n))))
    (hpc : Arm.read_pc s = R.pcOf j)
    (hprog : s.program = R.fb.program R.base) (herr : Arm.r .ERR s = .None)
    (hsp : spOf s = R.spB) (hd : d ≤ 31) (hm : m ≤ 31)
    (hend : Arm.read_pc (iterN R.step (if Arm.ConditionHolds cond.bits s then 2 else 3) s) =
      R.pcOf (j + 4)) :
    ∀ i < (if Arm.ConditionHolds cond.bits s then 2 else 3),
      R.GoodXNY Y (iterN R.step i s) ∧
      (0 < i → ∃ jj x t, j < jj ∧ jj < j + 4 ∧ R.L[jj]? = some (.ins x t) ∧
        Arm.r .PC (iterN R.step i s) = R.pcOf jj) := by
  have off {k : Nat} {x : Insn} (h : R.L[k]? = some (.ins x)) :
      R.pcOf (k + 1) = R.pcOf k + 4 := by
    simp only [RL.pcOf, lineOffset_succ _ _ _ h, Line.size, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have p1 := off ha
  have p2 : R.pcOf (j + 2) = R.pcOf j + 8 := by
    rw [show j + 2 = (j + 1) + 1 from rfl, off hb, p1, BitVec.add_assoc]
    rfl
  have p3 : R.pcOf (j + 3) = R.pcOf j + 12 := by
    rw [show j + 3 = (j + 2) + 1 from rfl, off hc, p2, BitVec.add_assoc]
    rfl
  have sa : R.step s =
      Arm.w .PC (Arm.read_pc s + if Arm.ConditionHolds cond.bits s then 12 else 4) s :=
    armStepX_of_line_sem hR.layout hR.lm hR.fit ha rfl hprog hpc herr
      (qSelect_line_sem _ s cond d m hd hm).1
  have pe (u : Arm.ArmState) (p : BitVec 64) :
      (Arm.w .PC p u).program = u.program ∧
      Arm.r .ERR (Arm.w .PC p u) = Arm.r .ERR u ∧
      spOf (Arm.w .PC p u) = spOf u := by
    simp [Arm.w_program, spOf, Arm.r_of_w_different]
  have fg {u : Arm.ArmState} (h : spOf u = R.spB) : R.Good u := Or.inr h
  have safe {u : Arm.ArmState} {a : Nat} {x : Insn} (hl : R.L[a]? = some (.ins x))
      (hp : Arm.r .PC u = R.pcOf a) (hh : x.hooked = false) (hr : x.loads = false)
      (hg : R.GoodX u) : R.GoodXNY Y u :=
    ⟨⟨hg, RL.noCallAt_of_line hR hl hp hh⟩, RL.readsIn_noLoad hR hl hp hr⟩
  intro i hi
  by_cases ht : Arm.ConditionHolds cond.bits s
  · simp only [ht, ite_true] at sa hend hi
    have h1 : Arm.r .PC (R.step s) = R.pcOf (j + 3) := by
      rw [sa, Arm.r_of_w_same, hpc, p3]
    have ⟨hp, he', hs⟩ := pe s (Arm.read_pc s + 12)
    have his : i = 0 ∨ i = 1 := by omega
    rcases his with rfl | rfl
    · refine ⟨safe ha hpc rfl rfl ?_, fun hi => absurd hi (by omega)⟩
      exact R.goodX_qSelect_line hR (cond := cond) (d := d) (n := n) (m := m)
        (by simp) (by simp) ha hc hpc h1 (fg hsp) herr hprog
    · change R.GoodXNY Y (R.step s) ∧ _
      refine ⟨safe he h1 rfl rfl ?_, fun _ => ⟨j + 3, _, _, by omega, by omega, he, h1⟩⟩
      exact R.goodX_qSelect_line hR (cond := cond) (d := d) (n := n) (m := m)
        (by simp) (by simp) he he h1 hend
        (fg (by rw [sa, hs, hsp])) (by rw [sa, he', herr]) (by rw [sa, hp, hprog])
  · simp only [ht, Bool.false_eq_true, ite_false] at sa hend hi
    have h1 : Arm.r .PC (R.step s) = R.pcOf (j + 1) := by
      rw [sa, Arm.r_of_w_same, hpc, p1]
    have ⟨hp, he', hs⟩ := pe s (Arm.read_pc s + 4)
    have hp1 : (R.step s).program = R.fb.program R.base := by rw [sa, hp, hprog]
    have he1 : Arm.r .ERR (R.step s) = .None := by rw [sa, he', herr]
    have hs1 : spOf (R.step s) = R.spB := by rw [sa, hs, hsp]
    have sb : R.step (R.step s) = Arm.w .PC (Arm.read_pc (R.step s) + 4)
        (Arm.w (.SFP (rnum d)) (Arm.r (.SFP (rnum m)) (R.step s)) (R.step s)) :=
      armStepX_of_line_sem hR.layout hR.lm hR.fit hb rfl hp1 h1 he1
        (qSelect_line_sem _ (R.step s) cond d m hd hm).2.1
    have h2 : Arm.r .PC (R.step (R.step s)) = R.pcOf (j + 2) := by
      rw [sb, Arm.r_of_w_same, show Arm.read_pc (R.step s) = _ from h1, p1, p2,
        BitVec.add_assoc]
      rfl
    have his : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases his with rfl | rfl | rfl
    · refine ⟨safe ha hpc rfl rfl ?_, fun hi => absurd hi (by omega)⟩
      exact R.goodX_qSelect_line hR (cond := cond) (d := d) (n := n) (m := m)
        (by simp) (by simp) ha ha hpc h1 (fg hsp) herr hprog
    · refine ⟨safe hb h1 rfl rfl ?_, fun _ => ⟨j + 1, _, _, by omega, by omega, hb, h1⟩⟩
      exact R.goodX_qSelect_line hR (cond := cond) (d := d) (n := n) (m := m)
        (by simp) (by simp) hb hb h1 h2 (fg hs1) he1 hp1
    · refine ⟨safe hc h2 rfl rfl ?_, fun _ => ⟨j + 2, _, _, by omega, by omega, hc, h2⟩⟩
      apply R.goodX_qSelect_line hR (cond := cond) (d := d) (n := n) (m := m)
        (by simp) (by simp) hc he h2 hend
      · apply fg
        simpa [iterN, sb, spOf, Arm.r_of_w_different] using hs1
      · simpa [iterN, sb, Arm.r_of_w_different] using he1
      · simpa [iterN, sb, Arm.w_program] using hp1

/-- The emitted select diamond meets the register-level instruction-run interface. -/
theorem runsAsNA_qSelect {R : RL} (hR : R.Wf) {Y : BitVec 64 → Prop} (d n m : Nat) (cond : Cond)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) :
    RunsAsNA R Y (fun env _ => execQSelect env d n m cond) (.vecCSel (.v d) (.v n) (.v m) cond)
      [.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v d) (.v m)), .ins (.b .skip),
        .ins (.fpuMove128 (.v d) (.v n))] (fun _ => True) := by
  intro j T s store w t hdrop hst hpc _ hex
  have emit : (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines R.ctx {} =
      .ok ([.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v d) (.v m)), .ins (.b .skip),
        .ins (.fpuMove128 (.v d) (.v n))], {}) := rfl
  have drop' := hdrop
  rw [← (qSelect_emission_stable emit).1 R.far] at drop'
  obtain ⟨he, hc⟩ := execQSelect_emitted_hooked (X := R.X) (H := R.H)
    hR.layout hR.lm hR.fit hst.prog hpc hst.err hd hn hm emit drop'
  have eq : iterN R.step (if Arm.ConditionHolds cond.bits s then 2 else 3) s = t :=
    Option.some.inj (he.symm.trans hex)
  have htrace := R.goodX_qSelect_trace hR (Y := Y) (j := j) (d := d) (n := n) (m := m)
    (s := s)
    (by have e := congrArg (·[0]?) hdrop; simpa [List.getElem?_drop] using e)
    (by have e := congrArg (·[1]?) hdrop; simpa [List.getElem?_drop] using e)
    (by have e := congrArg (·[2]?) hdrop; simpa [List.getElem?_drop] using e)
    (by have e := congrArg (·[3]?) hdrop; simpa [List.getElem?_drop] using e)
    hpc hst.prog hst.err hst.sp hd hm hc
  refine ⟨_, eq, ?_, fun i hi => (htrace i hi).1, fun i h0 hi => (htrace i hi).2 h0, ?_⟩
  · rw [← eq]; exact hc
  · split <;> simp

theorem runsAs_qSelect {R : RL} (hR : R.Wf) (d n m : Nat) (cond : Cond)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) :
    RunsAs R (fun env _ => execQSelect env d n m cond) (.vecCSel (.v d) (.v n) (.v m) cond)
      [.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v d) (.v m)), .ins (.b .skip),
        .ins (.fpuMove128 (.v d) (.v n))] (fun _ => True) := by
  intro j T s store w t hdrop hst hpc hpre hex
  obtain ⟨steps, he, hn, hg, _, _⟩ :=
    runsAsNA_qSelect hR (Y := fun _ => True) d n m cond hd hn hm j T s store w t hdrop hst hpc hpre hex
  exact ⟨steps, he, hn, fun i hi => (hg i hi).1.1⟩

/-- Realize an allocated virtual Q-select and reestablish the register-level
simulation relation at the next operation. -/
theorem realizes_qSelect {R : RL} (hR : R.Wf) {s : Arm.ArmState}
    {b k d n m : Nat} {cond : Cond} {allocs : Array Loc} {its : List RItem}
    {store : Loc → CV} {w w' : Arm.ArmState} {vb : VBlock}
    {ops : Array Operand} {outs : List CV}
    (hq : Q R s (.run ⟨b, .op k allocs :: its, store, w⟩))
    (hvb : R.vc.blocks[b]? = some vb)
    (hi : vb.insts[k]? = some (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond))
    (hops : (MInst.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond).operands = .ok ops)
    (hsz : allocs.size = ops.size)
    (hsem : R.sem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond)
      (((ops.zip allocs).toList.filter (·.1.isUse)).map (store ·.2)) w = some (outs, w', .next))
    (hlen : outs.length = ((ops.zip allocs).toList.filter (·.1.isDef)).length)
    (hk : k + 1 < vb.insts.size)
    (hmodel : R.sem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond) =
      qSelectSem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond))
    (hW' : Arm.r .ERR w' = .None ∧ w'.program = w.program) :
    ∃ steps c', MStep R.vc R.sem ckeep R.rf (.run ⟨b, .op k allocs :: its, store, w⟩) c' ∧
      Q R (iterN R.step steps s) c' ∧ ∀ a < steps, R.GoodX (iterN R.step a s) := by
  refine realizes_op_core_relaxX hR hq hvb hi hops hsz hsem hlen hk
    (exec := execQSelectInst) ?_ (Pre := fun _ => True) trivial ?_ hW'
  · intro env c wh os regs i' world ys world' hos hst hasg _ hw hal herr he
    rw [hmodel] at he
    obtain ⟨t, ht, hw', hf, hdef, hother, hcl⟩ :=
      os_qSelect R.F env d n m cond c wh os regs i' s world ys world'
        hos hst hasg hw hal herr he
    exact ⟨t, ht, hw', ⟨hf.1, fun a ha => hf.2.1 a (RL.FK_F ha), hf.2.2⟩, hdef, hother, hcl⟩
  · intro regs i' hasg _ _ hs
    obtain ⟨c, wh, hst⟩ := hs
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
    refine ⟨[.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v D) (.v M)), .ins (.b .skip),
      .ins (.fpuMove128 (.v D) (.v N))], fun _ => rfl, rfl, ?_, ?_, ?_⟩
    · intro ds h; cases h
    · intro us h; cases h
    · exact runsAs_qSelect hR D N M cond (by omega) (by omega) (by omega)

/-- Native Q-select realizes a frame-free segment of the allocated function. -/
theorem realizes_qSelectNAF {R : RL} (hR : R.Wf) {Y : BitVec 64 → Prop} {s : Arm.ArmState}
    {b k d n m j : Nat} {cond : Cond} {allocs : Array Loc} {its : List RItem}
    {ps : PState} {T : List Line} {store : Loc → CV} {w w' : Arm.ArmState} {vb : VBlock}
    {ops : Array Operand} {outs : List CV}
    (hq : QW R s j ps T (.run ⟨b, .op k allocs :: its, store, w⟩))
    (hvb : R.vc.blocks[b]? = some vb)
    (hi : vb.insts[k]? = some (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond))
    (hops : (MInst.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond).operands = .ok ops)
    (hsz : allocs.size = ops.size)
    (hsem : R.sem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond)
      (((ops.zip allocs).toList.filter (·.1.isUse)).map (store ·.2)) w = some (outs, w', .next))
    (hlen : outs.length = ((ops.zip allocs).toList.filter (·.1.isDef)).length)
    (hk : k + 1 < vb.insts.size)
    (hmodel : R.sem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond) =
      qSelectSem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond))
    (hW' : Arm.r .ERR w' = .None ∧ w'.program = w.program) :
    ∃ steps c', MStep R.vc R.sem ckeep R.rf (.run ⟨b, .op k allocs :: its, store, w⟩) c' ∧
      R.SegNA Y s j ps T (.run ⟨b, .op k allocs :: its, store, w⟩) c' steps ∧ R.FRFree s steps := by
  refine realizes_op_core_relaxXNAF hR hq hvb hi hops hsz hsem hlen hk
    (exec := execQSelectInst) ?_ (Pre := fun _ => True) trivial ?_ hW'
  · intro env c wh os regs i' world ys world' hos hst hasg _ hw hal herr he
    rw [hmodel] at he
    obtain ⟨t, ht, hw', hf, hdef, hother, hcl⟩ :=
      os_qSelect R.F env d n m cond c wh os regs i' s world ys world'
        hos hst hasg hw hal herr he
    exact ⟨t, ht, hw', ⟨hf.1, fun a ha => hf.2.1 a (RL.FK_F ha), hf.2.2⟩, hdef, hother, hcl⟩
  · intro regs i' hasg _ _ hs
    obtain ⟨c, wh, hst⟩ := hs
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
    refine ⟨[.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v D) (.v M)), .ins (.b .skip),
      .ins (.fpuMove128 (.v D) (.v N))], fun _ => rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro ln hln
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hln
      rcases hln with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro ds h; cases h
    · intro us h; cases h
    · exact runsAsNA_qSelect hR D N M cond (by omega) (by omega) (by omega)

end Backend.Proof
