import FV.E2E.I128SelectSource
import FV.E2E.I128SelectByte

namespace E2E.I128Select
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

private theorem put_ge {r q : Gpr} (h : r.val ≠ q.val) (v : BitVec 64) (s : Arm.ArmState) :
    xreg q.val (put r v s) = xreg q.val s := by
  apply put_other (r := r) (q := q) _ v s
  intro he
  apply h
  have he' := congrArg BitVec.toNat he
  simpa [rn, Nat.mod_eq_of_lt (show r.val < 32 by have := r.isLt; omega),
    Nat.mod_eq_of_lt (show q.val < 32 by have := q.isLt; omega)] using he'.symm

private def movZ (d : Gpr) (k : Nat) : Insn := .movWide .movZ true (g d) ⟨k, 0⟩

private theorem movZ_steps (e : Env) (s : Arm.ArmState) (d : Gpr) (k : Nat) (hk : k < 65536) :
    StepsOk e [.ins (movZ d k)] s (put d (BitVec.ofNat 64 k) s) := by
  obtain ⟨a, enc, exec⟩ := exec_movz e (gprBound d) hk s
  apply ins_put (a := a) enc
  rw [exec, put, nextPC, rn, Arm.w_of_w_commute (by simp)]

def subZero (r : Gpr) : Insn := .aluRRR .subS true .xzr (g r) .xzr

theorem subZero_steps (e : Env) (s : Arm.ArmState) (r : Gpr) :
    StepsOk e [.ins (subZero r)] s (withFlags s (cmpPS true (xreg r.val s) 0)) := by
  let a : Arm.ArmInst := .DPR (.Add_sub_shifted_reg
    { sf := 1, op := 1, S := 1, shift := 0, Rm := 31, imm6 := 0, Rn := rn r, Rd := 31 })
  apply ins_flags (a := a)
  · simp [a, subZero, g, rn, Insn.toArmInst, Insn.armFields, Reg.encZR,
      ALUOp.addSub?, Arm.ArmInst.norm, gprBound, b1, uField]
  · simp [a, Arm.exec_inst, Arm.DPR.exec_add_sub_shifted_reg, Arm.write_gpr_zr,
      Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.decode_shift, Arm.shift_reg,
      cmpPS, cmpFlags, withFlags, nextPC, ofNat5_ne31 (gprBound r), rn, xreg]

private def narrowZext (n : Narrow) : Insn := .bfm .uBfm false (.x 6) (.x 0) 0 (n.width - 1)

private theorem narrow_zext_steps (e : Env) (s : Arm.ArmState) (n : Narrow) :
    StepsOk e [.ins (narrowZext n)] s (put 6 (n.val (xreg 0 s)) s) := by
  let a : Arm.ArmInst := .DPI (.Bitfield
    (Arm.Bitfield_cls.mk 0#1 2#2 0b100110#6 0#1 0#6 (BitVec.ofNat 6 (n.width - 1)) 0#5 6#5))
  apply ins_put (a := a)
  · cases n <;> rfl
  · have hb := exec_bfm32 2#2 (.inr rfl) 0 (n.width - 1) (by decide)
        (by cases n <;> decide) 0#5 6#5 s
    change Arm.DPI.exec_bitfield (Arm.Bitfield_cls.mk 0#1 2#2 0b100110#6 0#1 0#6
      (BitVec.ofNat 6 (n.width - 1)) 0#5 6#5) s = _
    rw [hb, ite_eq_right (by decide : (2#2) ≠ 0#2), bfm_uxt]
    have hn : n.width - 1 + 1 = n.width := by cases n <;> decide
    have hn' : n.width ≤ 32 := by cases n <;> decide
    rw [hn]
    simp [Arm.write_pc, Arm.read_pc, Arm.write_gpr_zr, Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr,
      Arm.r_of_w_different, put, nextPC, rn, Narrow.val, xreg, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ hn', BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    change Arm.w .PC _ (Arm.w (.GPR 6#5) _ s) = Arm.w (.GPR 6#5) _ (Arm.w .PC _ s)
    rw [Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .GPR 6#5)]
    rw [BitVec.setWidth_setWidth (by omega : ¬ (32 < n.width ∧ 32 < 64))]

private def immRegs (o : Width) : Registers :=
  if o = .w128 then ⟨0, 1, 10, 11⟩ else ⟨0, 1, 7, 8⟩

def Predicate.armCond (p : Predicate) (i : Width) : Cond :=
  match p with
  | .argument => .ne
  | .immediate cc _ => if i = .w128 then cond cc else condOf cc

def Predicate.code (p : Predicate) (i o : Width) : List Line :=
  match p, i with
  | .argument, .w128 => [.ins (orr 7), .ins (subZero 7)]
  | .argument, _ => [.ins (narrowTest .byte)]
  | .immediate cc k, .w128 =>
    let r := immRegs o
    [.ins (movZ r.yl k), .ins (movZ r.yh 0)] ++ flagsFor cc r
  | .immediate _ k, .w64 => [.ins (cmpImm true 0 k)]
  | .immediate _ k, .w32 => [.ins (cmpImm false 0 k)]
  | .immediate _ k, .w16 => [.ins (narrowZext .half), .ins (cmpImm false 6 k)]
  | .immediate cc k, .w8 =>
    if signedCC cc then signedByteCode k else [.ins (narrowZext .byte), .ins (cmpImm false 6 k)]

private def SameArgs (s t : Arm.ArmState) : Prop :=
  ∀ r : Gpr, 2 ≤ r.val → r.val ≤ 5 → xreg r.val t = xreg r.val s

private theorem SameArgs.trans {s t u : Arm.ArmState} (h : SameArgs s t) (g : SameArgs t u) : SameArgs s u :=
  fun r lo hi => (g r lo hi).trans (h r lo hi)

private theorem put_args (r : Gpr) (hr : 6 ≤ r.val) (v : BitVec 64) (s : Arm.ArmState) : SameArgs s (put r v s) :=
  fun q _ hi => put_ge (r := r) (q := q) (by omega) v s

private theorem flag_args (s : Arm.ArmState) (p : Arm.PState) : SameArgs s (withFlags s p) :=
  fun r _ _ => flags_reg s p r

private theorem flag_cond (s : Arm.ArmState) (w : Bool) (x : BitVec 64) (imm : Nat) (cc : Clif.IntCC) :
    Arm.ConditionHolds (condOf cc).bits (withFlags s (cmpPS w x imm)) =
      if w then Clif.Sem.intcc cc x (BitVec.ofNat 64 imm)
      else Clif.Sem.intcc cc (x.setWidth 32) (BitVec.ofNat 32 imm) := by
  unfold withFlags
  rw [conditionHolds_write_pstate]
  cases w
  · exact condOn_cmp_32 ..
  · exact condOn_cmp_64 ..

private theorem narrow_cmp (e : Env) (s : Arm.ArmState) (n : Narrow) (cc : Clif.IntCC) (k : Nat)
    (hk : k < 4096) (hkb : k < 2^n.width) (uns : signedCC cc = false) :
    ∃ t, StepsOk e [.ins (narrowZext n), .ins (cmpImm false 6 k)] s t ∧ Keeps s t ∧ SameArgs s t ∧
      Arm.ConditionHolds (condOf cc).bits t = Clif.Sem.intcc cc ((xreg 0 s).setWidth n.width) (BitVec.ofNat n.width k) := by
  let v := n.val (xreg 0 s)
  let u := put 6 v s
  let p := cmpPS false v k
  have h := cmpImm_steps {e with pc := e.pc+4} u false 6 k hk
  rw [put_same 6 v s] at h
  refine ⟨withFlags u p, StepsOk.append (narrow_zext_steps e s n) h,
    (put_keeps 6 v s).trans (keeps_flags u p), (put_args 6 (by decide) v s).trans (flag_args u p), ?_⟩
  have hw : n.width ≤ 32 := by cases n <;> decide
  have hu : v.setWidth 32 = ((xreg 0 s).setWidth n.width).zeroExtend 32 :=
    BitVec.setWidth_setWidth_of_le _ (by decide)
  have he : BitVec.ofNat 32 k = (BitVec.ofNat n.width k).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hkb]
  have hf := flag_cond u false v k cc
  change Arm.ConditionHolds (condOf cc).bits (withFlags u p) = _ at hf
  rw [hf]
  simp only [Bool.false_eq_true, ite_false, hu, he]
  cases n
  · exact intcc_zeroExtend_8 cc uns _ _
  · exact intcc_zeroExtend_16 cc uns _ _

private theorem wide_cmp (e : Env) (s : Arm.ArmState) (o : Width) (cc : Clif.IntCC) (k : Nat) (hk : k < 4096) :
    ∃ t, StepsOk e ((Predicate.immediate cc k).code .w128 o) s t ∧ Keeps s t ∧ SameArgs s t ∧
      Arm.ConditionHolds (cond cc).bits t = (Predicate.immediate cc k).eval .w128 s := by
  let r := immRegs o
  let xl := BitVec.ofNat 64 k
  let u := put r.yl xl s
  let v := put r.yh 0#64 u
  have h1 := movZ_steps e s r.yl k (by omega)
  have h2 := movZ_steps {e with pc := e.pc+4} u r.yh 0 (by decide)
  let rs := if swapped cc then r.swap else r
  obtain ⟨t, ht, hkT, hregs, hf⟩ := flags_steps_preserve {e with pc := e.pc+8} (eqChain cc) rs v
  have h2lo : 6 ≤ r.yl.val := by cases o <;> decide
  have h2hi : 6 ≤ r.yh.val := by cases o <;> decide
  refine ⟨t, StepsOk.append (StepsOk.append h1 h2) ht,
    ((put_keeps _ _ _).trans (put_keeps _ _ _)).trans hkT,
    ((put_args _ h2lo _ _).trans (put_args _ h2hi _ _)).trans (fun g _ _ => hregs g), ?_⟩
  have vx0 : xreg 0 v = xreg 0 s := by
    change xreg (0 : Gpr).val v = _
    rw [put_ge (r := r.yh) (q := 0) (by omega), put_ge (r := r.yl) (q := 0) (by omega)]
    rfl
  have vx1 : xreg 1 v = xreg 1 s := by
    change xreg (1 : Gpr).val v = _
    rw [put_ge (r := r.yh) (q := 1) (by omega), put_ge (r := r.yl) (q := 1) (by omega)]
    rfl
  have hrs : r.yh.val ≠ r.yl.val := by cases o <;> decide
  have vy : xreg r.yl.val v = xl := by rw [put_ge hrs, put_same]
  have vz : xreg r.yh.val v = 0#64 := put_same ..
  have hLit : literal .w128 k = 0#64 ++ xl := by
    change xl.setWidth 128 = 0#64 ++ xl
    apply BitVec.eq_of_toNat_eq
    have hs : xl.toNat < 2^128 := by have := xl.isLt; omega
    simp only [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or, Nat.mod_eq_of_lt hs]
  have rx0 : r.xl.val = 0 := by cases o <;> rfl
  have rx1 : r.xh.val = 1 := by cases o <;> rfl
  have h := condition cc (xreg r.xl.val v) (xreg r.xh.val v) (xreg r.yl.val v) (xreg r.yh.val v)
  dsimp only at h
  have hc : Arm.ConditionHolds (cond cc).bits t =
      Clif.Sem.intcc cc (xreg r.xh.val v ++ xreg r.xl.val v) (xreg r.yh.val v ++ xreg r.yl.val v) := by
    rw [hf]
    cases hs : swapped cc <;> simpa only [rs, hs, Bool.false_eq_true, ite_true, ite_false, Registers.swap] using h
  rw [hc, rx0, rx1, vx0, vx1, vy, vz, ← hLit]
  rfl

theorem wide_cmp_keep (e : Env) (s : Arm.ArmState) (o : Width) (cc : Clif.IntCC) (k : Nat) (hk : k < 4096) :
    ∃ t, StepsOk e ((Predicate.immediate cc k).code .w128 o) s t ∧ Keeps s t ∧
      Arm.ConditionHolds (cond cc).bits t = (Predicate.immediate cc k).eval .w128 s := by
  obtain ⟨t, ht, hk, _, hc⟩ := wide_cmp e s o cc k hk
  exact ⟨t, ht, hk, hc⟩

private theorem predicate_steps (e : Env) (s : Arm.ArmState) (p : Predicate) (i o : Width) (ok : p.supported i) :
    ∃ t, StepsOk e (p.code i o) s t ∧ Keeps s t ∧ SameArgs s t ∧
      Arm.ConditionHolds (p.armCond i).bits t = p.eval i s := by
  cases p with
  | argument =>
    rcases ok with rfl | rfl
    · obtain ⟨t, ht, hk, hg, hv⟩ := narrow_test_steps e s .byte
      exact ⟨t, ht, hk, fun r _ _ => hg r, hv⟩
    · let v := xreg 0 s ||| xreg 1 s
      let u := put 7 v s
      let p := cmpPS true v 0
      have ht := subZero_steps {e with pc := e.pc + 4} u 7
      rw [put_same 7 v s] at ht
      exact ⟨withFlags u p, StepsOk.append (orr_steps e s 7) ht,
        (put_keeps 7 v s).trans (keeps_flags u p), (put_args 7 (by decide) v s).trans (flag_args u p),
        (cmpTruth_ne u true v).trans (pair_truth _ _)⟩
  | immediate cc imm =>
    obtain ⟨hk, hsz, hu⟩ := ok
    cases i with
    | w8 =>
      cases hs : signedCC cc with
      | true =>
        obtain ⟨t, ht, hk', ha, hc⟩ := signedByte_steps e s cc imm hk hs
        exact ⟨t, by simpa only [Predicate.code, hs, ite_true] using ht, hk', ha, hc⟩
      | false =>
        obtain ⟨t, ht, hk', ha, hc⟩ := narrow_cmp e s .byte cc imm hk hsz hs
        exact ⟨t, by simpa only [Predicate.code, hs, Bool.false_eq_true, ite_false] using ht, hk', ha, hc⟩
    | w16 => exact narrow_cmp e s .half cc imm hk hsz (hu rfl)
    | w32 => exact ⟨_, cmpImm_steps e s false 0 imm hk, keeps_flags .., flag_args s _, flag_cond s false _ imm cc⟩
    | w64 => exact ⟨_, cmpImm_steps e s true 0 imm hk, keeps_flags .., flag_args s _, flag_cond s true _ imm cc⟩
    | w128 => exact wide_cmp e s o cc imm hk

def selectCode (o : Width) (c : Cond) : List Line :=
  if o = .w128 then [.ins (csel 0 2 4 c), .ins (csel 1 3 5 c)] else [.ins (csel 0 2 3 c)]

def code (p : Predicate) (i o : Width) : List Line := p.code i o ++ selectCode o (p.armCond i)

private theorem select_steps (e : Env) (s u : Arm.ArmState) (o : Width) (c : Cond) (hs : SameArgs s u) :
    ∃ t, StepsOk e (selectCode o c) u t ∧ Keeps u t ∧
      o.read 0 t = result o (Arm.ConditionHolds c.bits u) s := by
  let b := Arm.ConditionHolds c.bits u
  have u2 : xreg 2 u = xreg 2 s := hs 2 (by decide) (by decide)
  have u3 : xreg 3 u = xreg 3 s := hs 3 (by decide) (by decide)
  cases o with
  | w128 =>
    have u4 : xreg 4 u = xreg 4 s := hs 4 (by decide) (by decide)
    have u5 : xreg 5 u = xreg 5 s := hs 5 (by decide) (by decide)
    let a := if b then xreg 2 s else xreg 4 s
    let d := if b then xreg 3 s else xreg 5 s
    let v := put 0 a u
    let t := put 1 d v
    have h1 : StepsOk e [.ins (csel 0 2 4 c)] u v := by
      have he := csel_steps e u 0 2 4 c
      change StepsOk e _ u (put 0 (if b then xreg 2 u else xreg 4 u) u) at he
      rw [u2, u4] at he
      exact he
    have h2 : StepsOk {e with pc := e.pc+4} [.ins (csel 1 3 5 c)] v t := by
      have he := csel_steps {e with pc := e.pc+4} v 1 3 5 c
      change StepsOk _ _ v (put 1 (if Arm.ConditionHolds c.bits v then xreg 3 v else xreg 5 v) v) at he
      rw [show xreg 3 v = xreg 3 u from put_other (q := 3) (by decide) a u,
        show xreg 5 v = xreg 5 u from put_other (q := 5) (by decide) a u, put_cond, u3, u5] at he
      exact he
    refine ⟨t, StepsOk.append h1 h2, (put_keeps 0 a u).trans (put_keeps 1 d v), ?_⟩
    have ht0 : xreg 0 t = a := (put_other (q := 0) (by decide) d v).trans (put_same 0 a u)
    have ht1 : xreg 1 t = d := put_same 1 d v
    simp only [Width.read, Width.bits, Nat.zero_add, ht0, ht1]
    change (⟨.i128, d ++ a⟩ : Clif.Val) = result .w128 b s
    dsimp only [a, d]
    cases b <;> rfl
  | w8 | w16 | w32 | w64 =>
    let a := if b then xreg 2 s else xreg 3 s
    let v := put 0 a u
    have h1 := csel_steps e u 0 2 3 c
    change StepsOk e _ u (put 0 (if b then xreg 2 u else xreg 3 u) u) at h1
    rw [u2, u3] at h1
    refine ⟨v, h1, put_keeps 0 a u, ?_⟩
    all_goals simp only [Width.read, Width.bits, show xreg 0 v = a from put_same 0 a u]
    all_goals (change _ = result _ b s; dsimp only [a]; cases b <;> rfl)

theorem codeSteps (e : Env) (s : Arm.ArmState) (p : Predicate) (i o : Width) (ok : p.supported i) :
    ∃ t, StepsOk e (code p i o) s t ∧ Keeps s t ∧ o.read 0 t = result o (p.eval i s) s := by
  obtain ⟨u, hu, hku, hs, hc⟩ := predicate_steps e s p i o ok
  obtain ⟨t, ht, hkt, hr⟩ := select_steps {e with pc := e.pc + 4 * (p.code i o).length} s u o (p.armCond i) hs
  rw [hc] at hr
  exact ⟨t, StepsOk.append hu ht, hku.trans hkt, hr⟩

theorem predicate_lines (p : Predicate) (i o : Width) :
    ∀ ln ∈ p.code i o, ∃ ins tr, ln = .ins ins tr ∧ ins.hooked = false := by
  intro ln h
  cases p with
  | argument =>
    cases i <;> simp only [Predicate.code, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      first | (rcases h with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩) | (subst ln; exact ⟨_, _, rfl, rfl⟩)
  | immediate cc k =>
    cases i with
    | w128 =>
      rcases List.mem_append.mp h with hp | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
      · exact bodyLines cc (immRegs o) ln (List.mem_append_left _ hq)
    | w8 =>
      cases hs : signedCC cc
      · simp only [Predicate.code, hs, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
      · exact signedByte_lines k ln (by simpa only [Predicate.code, hs, ite_true] using h)
    | w16 | w32 | w64 =>
      all_goals simp only [Predicate.code, List.mem_cons, List.not_mem_nil, or_false] at h
      all_goals first | (rcases h with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩) | (subst ln; exact ⟨_, _, rfl, rfl⟩)

theorem codeLines (p : Predicate) (i o : Width) :
    ∀ ln ∈ code p i o, ∃ ins tr, ln = .ins ins tr ∧ ins.hooked = false := by
  intro ln h
  rcases List.mem_append.mp h with hp | hq
  · exact predicate_lines p i o ln hp
  · cases o <;> simp only [selectCode, reduceCtorEq, ite_true, ite_false,
      List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      first | (rcases hq with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩) | (subst ln; exact ⟨_, _, rfl, rfl⟩)

end E2E.I128Select
