import FV.Backend.Proof.IselFloatFma
import FV.Backend.Proof.IselFmaNegY
import FV.Clif.RunFma

/-!
# Scalar FMA rule 3: match, emit, and step

The actual `fmadd`/`fnmsub` rule 3 matches and RHS evaluations determine the emitted
`fmsub`/`fnmadd` and the operand of the folded `fneg`. The resulting VCode instruction
selects concrete bits permitted by `Clif.StepFma`, binding the same bits in its fresh
vreg and in the source successor. This is an instruction-local bridge, not a change to
the deterministic root or driver theorems.
-/

namespace Backend.Proof

open Backend Isle Isle.Interp Isle.Aarch64

set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
/-- Inverting the actual `fmadd` rule 3 (`lower.isle:633`): `def_inst` on the second
operand supplies the argument to the emitted `fmsub`. -/
theorem rule633_fpu3 {p : Program} (hp : Data p) {ctx : Ctx} {f : Clif.Function}
    (hctx : CtxInvT f ctx) {cfg : Config} (hc : cfg.checkOverlap = false)
    {w x y z m n : Nat} (hw : w = 32 ∨ w = 64) {s s1 s' : LState × Array RuleId}
    {e : Interp.Env V} {v : V}
    (hm : (matchRule p (sem ctx) cfg (m + 20) rule_lower_633
      [.ty (.float w), .value x, .value y, .value z]).run s = .ok (some e, s1))
    (he : (evalExpr p (sem ctx) cfg (n + 120) rule_lower_633.rhs e).run s1 = .ok (some v, s')) :
    ∃ y0, FnegDef ctx y y0 ∧ Fpu3Res ctx .mSub w x y0 z s.1 s'.1 v := by
  isel_inv' hp [] at hm he
  fneg_facts y
  obtain ⟨h695⟩ : Nonempty (ApplyInternal _ _ _ _ 27 695 _ _ _ _) := ⟨‹_›⟩
  exact ⟨x0, fnegDef_of hdi hii hdd, fmsub_ok hp hc (by omega) hw h695⟩

set_option maxHeartbeats 4000000 in
/-- Inverting the actual `fnmsub` rule 3 (`lower.isle:635`): `def_inst` on the second
operand supplies the argument to the emitted `fnmadd`. -/
theorem rule635_fpu3 {p : Program} (hp : Data p) {ctx : Ctx} {f : Clif.Function}
    (hctx : CtxInvT f ctx) {cfg : Config} (hc : cfg.checkOverlap = false)
    {w x y z m n : Nat} (hw : w = 32 ∨ w = 64) {s s1 s' : LState × Array RuleId}
    {e : Interp.Env V} {v : V}
    (hm : (matchRule p (sem ctx) cfg (m + 20) rule_lower_635
      [.ty (.float w), .value x, .value y, .value z]).run s = .ok (some e, s1))
    (he : (evalExpr p (sem ctx) cfg (n + 120) rule_lower_635.rhs e).run s1 = .ok (some v, s')) :
    ∃ y0, FnegDef ctx y y0 ∧ Fpu3Res ctx .nMAdd w x y0 z s.1 s'.1 v := by
  isel_inv' hp [] at hm he
  fneg_facts y
  obtain ⟨h694⟩ : Nonempty (ApplyInternal _ _ _ _ 27 694 _ _ _ _) := ⟨‹_›⟩
  exact ⟨x0, fnegDef_of hdi hii hdd, fnmadd_ok hp hc (by omega) hw h694⟩

set_option maxHeartbeats 4000000 in
/-- The actual addend-folding root passes the extracted addend to `fnmsub`.
Together with `fnegDef_clif`, this supplies `fmaRule3_step`'s addend premise
when `fnmsub` selects rule 3. -/
theorem rule609_fneg_addend {p : Program} (hp : Data p) {ctx : Ctx} {f : Clif.Function}
    (hctx : CtxInvT f ctx) {cfg : Config} {m n ii : Nat} {info : IInfo}
    (hi : ctx.insts[ii]? = some info) {ty : Clif.Ty} {x y z : Nat}
    (hic : info.clif = some (.float .fma ty [x, y, z]))
    {st st1 st' : LState × Array RuleId} {e : Interp.Env V} {out : V}
    (hm : (matchRule p (sem ctx) cfg (m + 20) rule_lower_609 [.inst ii]).run st =
      .ok (some e, st1))
    (he : (evalExpr p (sem ctx) cfg (n + 300) rule_lower_609.rhs e).run st1 =
      .ok (some out, st')) :
    ∃ a k₁ k₂ mid reg, FnegDef ctx z a ∧
      ApplyInternal p (sem ctx) cfg k₁ 27 696
        [.ty (CTy.ofClif ty), .value x, .value y, .value a] st reg mid ∧
      ApplyInternal p (sem ctx) cfg k₂ 25 172 [reg] mid out st' := by
  obtain ⟨ty', x', y', z', hi', _, hd⟩ := fma_front hp hctx hi hic rfl hp.t2402
    term_2402_kind (m := m + 19) hm
  cases hi'
  isel_inv' hp [ext_ty_scalar_float_iff] at hm he
  obtain ⟨h172⟩ : Nonempty (ApplyInternal _ _ _ _ 25 172 _ _ _ _) := ⟨‹_›⟩
  obtain ⟨h696⟩ : Nonempty (ApplyInternal _ _ _ _ 27 696 _ _ _ _) := ⟨‹_›⟩
  obtain ⟨hva⟩ : Nonempty (externExtract ctx T.value_array_3 _ _ = _) := ⟨‹_›⟩
  obtain ⟨hdi⟩ : Nonempty (externExtract ctx T.def_inst _ _ = _) := ⟨‹_›⟩
  obtain ⟨hidv⟩ : Nonempty (externExtract ctx T.inst_data_value _ _ = _) := ⟨‹_›⟩
  obtain ⟨hw⟩ : Nonempty (V.data 152 24 _ = _) := ⟨‹_›⟩
  obtain rfl := info_of_data hi (by assumption) hw
  rw [hd] at hw
  simp only [V.data.injEq, List.cons.injEq, true_and, and_true] at hw
  subst hw
  rw [ext_value_array_3'] at hva
  cases hva
  rw [ext_def_inst_iff] at hdi
  obtain ⟨j, hj, hdi⟩ := hdi
  simp only [List.cons.injEq, and_true] at hdi
  subst hdi
  rw [ext_inst_data_value_iff] at hidv
  obtain ⟨infoz, hiz, hidv⟩ := hidv
  simp only [List.cons.injEq, and_true] at hidv
  obtain ⟨-, hdz⟩ := hidv
  obtain ⟨z0, rfl⟩ := fneg_data_value hctx hj hiz hdz
  rw [float_resTy hctx (fun cc h => by cases h) hi hic] at h696
  exact ⟨z0, fnegDef_of hj hiz hdz, _, _, _, _, h696, h172⟩

/-- Just the `fneg` consistency needed for rule 3. A previously chosen `fma` result need
not coincide with the deterministic `fma` representative to satisfy this invariant. -/
def FnegFrameCons (ctx : Ctx) (fr : Clif.Frame) : Prop :=
  ∀ {x x0 : Nat} {ty : Clif.Ty} {v : BitVec ty.width},
    NegSrc ctx true x x0 → fr.regs x = some ⟨ty, v⟩ →
    ∃ v0, fr.regs x0 = some ⟨ty, v0⟩ ∧ Clif.FSem.lift1 IEEE.neg ty v = some v0

theorem DFGCons.fnegFrameCons {ctx : Ctx} {fr : Clif.Frame} (hdf : DFGCons ctx fr) :
    FnegFrameCons ctx fr := by
  intro x x0 ty v hs hv
  obtain ⟨j, info, ty', hj, hi, hcl⟩ := hs
  obtain ⟨a, ha, hev⟩ := fneg_def_val hdf hj hi hcl hv
  rcases evalFloat_fneg_inv hev with ⟨b, rfl, rfl, he⟩ | ⟨b, rfl, rfl, he⟩ <;>
    cases he <;> exact ⟨b, ha, by simp [Clif.FSem.lift1, ieee_neg_neg]⟩

private theorem folded_result (o : FPUOp3) (ho : o = .mSub ∨ o = .nMAdd)
    (f : IEEE.Fmt) (hf : 0 < f.F) (x y z : IEEE.Bits f) :
    Clif.FSem.FmaResult f x y z
      (fpu3Val o f x (IEEE.neg f y) (bif negA o then IEEE.neg f z else z)) := by
  rcases ho with rfl | rfl
  · simpa only [negA, Bool.cond_false, ieee_neg_neg] using
      fmsub_negY_permitted f hf x (IEEE.neg f y) z
  · simpa only [negA, Bool.cond_true, ieee_neg_neg] using
      fnmadd_negY_permitted f hf x (IEEE.neg f y) (IEEE.neg f z)

/-- The retained instruction reads only the original inputs (the folded `fneg` SSA bindings
need not have VCode definitions). This version also applies to checked emitted code. -/
theorem fmaRule3_step_on_regs
    {F : BitVec 64 → Prop} {isem : Sem} (hR : Refines F isem) {env : Clif.Env} {cp : Clif.Program}
    {s : Clif.State} {rest : List Clif.Stmt} {ty : Clif.Ty} {w x y z y0 a dst : Nat}
    (hwidth : (ty = .f32 ∧ w = 32) ∨ (ty = .f64 ∧ w = 64))
    {o : FPUOp3} (ho : o = .mSub ∨ o = .nMAdd)
    {d : Nat} {cn cm ca : RegClass}
    {ρ : Nat → CV}
    (hbody : s.frame.body = ⟨[dst], .float .fma ty [x, y, z]⟩ :: rest)
    {vx vy vz : BitVec ty.width}
    (hargs : s.frame.getMany [x, y, z] = .ok [⟨ty, vx⟩, ⟨ty, vy⟩, ⟨ty, vz⟩])
    (hx : (ρ x).setWidth ty.width = vx)
    (hy : Clif.FSem.lift1 IEEE.neg ty vy = some ((ρ y0).setWidth ty.width))
    (hz : if negA o then Clif.FSem.lift1 IEEE.neg ty vz = some ((ρ a).setWidth ty.width)
      else (ρ a).setWidth ty.width = vz) :
    ∃ r out, PRun F isem
      [.fpuRRRR o (fmaSize w) (.vreg d .float) (.vreg x cn) (.vreg y0 cm) (.vreg a ca)]
      ρ (upd ρ d out) ∧ VHolds ⟨ty, r⟩ out ∧
      Clif.StepFma env cp s (Clif.continueWith s rest [dst] [⟨ty, r⟩] s.mem) := by
  let i := MInst.fpuRRRR o (fmaSize w) (.vreg d .float) (.vreg x cn) (.vreg y0 cm) (.vreg a ca)
  have finish (r : BitVec ty.width) (out : CV)
      (hw : fpu3Out o (fmaSize w) (ρ x) (ρ y0) (ρ a) = some out)
      (hhold : VHolds ⟨ty, r⟩ out) (hallowed : Clif.FSem.FmaResultAt ty vx vy vz r) :
      ∃ r out, PRun F isem [i] ρ (upd ρ d out) ∧ VHolds ⟨ty, r⟩ out ∧
        Clif.StepFma env cp s (Clif.continueWith s rest [dst] [⟨ty, r⟩] s.mem) := by
    refine ⟨r, out, ?_, hhold, .scalar hbody hargs hallowed⟩
    exact prun_cons hR rfl (outs := [out]) (fun u => by
      show ispecFP i [ρ x, ρ y0, ρ a] u = _
      simp only [i, ispecFP, hw, Option.map_some]
      rfl) rfl (prun_nil _)
  rcases hwidth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hyb : (ρ y0).setWidth 32 = IEEE.neg .b32 vy := (Option.some.inj hy).symm
    have hzb : (ρ a).setWidth 32 = (bif negA o then IEEE.neg .b32 vz else vz) := by
      cases hg : negA o <;>
        simp only [hg, Bool.false_eq_true, ite_false, ite_true] at hz ⊢
      · exact hz
      · exact (Option.some.inj hz).symm
    let r := fpu3Val o .b32 vx (IEEE.neg .b32 vy) (bif negA o then IEEE.neg .b32 vz else vz)
    refine finish r (r.setWidth 128) ?_ (vholds_f32' _) (folded_result o ho .b32 (by decide) vx vy vz)
    change some ((fpu3Val o .b32 ((ρ x).setWidth 32) ((ρ y0).setWidth 32)
      ((ρ a).setWidth 32)).setWidth 128) = _
    rw [show (ρ x).setWidth 32 = vx from hx, hyb, hzb]
  · have hyb : (ρ y0).setWidth 64 = IEEE.neg .b64 vy := (Option.some.inj hy).symm
    have hzb : (ρ a).setWidth 64 = (bif negA o then IEEE.neg .b64 vz else vz) := by
      cases hg : negA o <;>
        simp only [hg, Bool.false_eq_true, ite_false, ite_true] at hz ⊢
      · exact hz
      · exact (Option.some.inj hz).symm
    let r := fpu3Val o .b64 vx (IEEE.neg .b64 vy) (bif negA o then IEEE.neg .b64 vz else vz)
    refine finish r (r.setWidth 128) ?_ (vholds_f64' _) (folded_result o ho .b64 (by decide) vx vy vz)
    change some ((fpu3Val o .b64 ((ρ x).setWidth 64) ((ρ y0).setWidth 64)
      ((ρ a).setWidth 64)).setWidth 128) = _
    rw [show (ρ x).setWidth 64 = vx from hx, hyb, hzb]

/-- Specialization to the machine instruction emitted by the actual lowering rule. -/
theorem fmaRule3_step_of_emit_bits {f : Clif.Function} {ctx : Ctx} (hctx : CtxInvT f ctx)
    {F : BitVec 64 → Prop} {isem : Sem} (hR : Refines F isem) {env : Clif.Env} {cp : Clif.Program}
    {s : Clif.State} {rest : List Clif.Stmt} {ty : Clif.Ty} {w x y z y0 a dst : Nat}
    (hwidth : (ty = .f32 ∧ w = 32) ∨ (ty = .f64 ∧ w = 64))
    {o : FPUOp3} (ho : o = .mSub ∨ o = .nMAdd)
    {st st' : LState} {v : V} (hemit : Fpu3Res ctx o w x y0 a st st' v)
    {ρ : Nat → CV}
    (hbody : s.frame.body = ⟨[dst], .float .fma ty [x, y, z]⟩ :: rest)
    {vx vy vz : BitVec ty.width}
    (hargs : s.frame.getMany [x, y, z] = .ok [⟨ty, vx⟩, ⟨ty, vy⟩, ⟨ty, vz⟩])
    (hx : (ρ x).setWidth ty.width = vx)
    (hy : Clif.FSem.lift1 IEEE.neg ty vy = some ((ρ y0).setWidth ty.width))
    (hz : if negA o then Clif.FSem.lift1 IEEE.neg ty vz = some ((ρ a).setWidth ty.width)
      else (ρ a).setWidth ty.width = vz) :
    ∃ mi r out, st'.emitted = st.emitted.push mi ∧
      PRun F isem [mi] ρ (upd ρ st.nextVreg out) ∧ VHolds ⟨ty, r⟩ out ∧
      Clif.StepFma env cp s (Clif.continueWith s rest [dst] [⟨ty, r⟩] s.mem) := by
  obtain ⟨rn, rm, ra, hrn, hrm, hra, rfl, rfl⟩ := hemit
  obtain rfl := hctx.valueReg x rn hrn
  obtain rfl := hctx.valueReg y0 rm hrm
  obtain rfl := hctx.valueReg a ra hra
  obtain ⟨r, out, hrun, hold, step⟩ := fmaRule3_step_on_regs hR hwidth ho (d := st.nextVreg)
    (cn := valClassOf ctx x) (cm := valClassOf ctx y0) (ca := valClassOf ctx a) hbody hargs hx hy hz
  exact ⟨_, r, out, rfl, hrun, hold, step⟩

/-- The local rule simulation when all SSA values do have virtual registers.
`fmaRule3_step_of_emit_bits` needs only the operands that survive cleanup. -/
theorem fmaRule3_step_of_emit {f : Clif.Function} {ctx : Ctx} (hctx : CtxInvT f ctx)
    {F : BitVec 64 → Prop} {isem : Sem} (hR : Refines F isem) {env : Clif.Env} {cp : Clif.Program}
    {s : Clif.State} {rest : List Clif.Stmt} {ty : Clif.Ty} {w x y z y0 a dst : Nat}
    (hwidth : (ty = .f32 ∧ w = 32) ∨ (ty = .f64 ∧ w = 64))
    {o : FPUOp3} (ho : o = .mSub ∨ o = .nMAdd)
    (hy0 : NegSrc ctx true y y0) (ha : NegSrc ctx (negA o) z a)
    {st st' : LState} {v : V} (hemit : Fpu3Res ctx o w x y0 a st st' v)
    {ρ : Nat → CV} (hvals : ValsHeld s.frame ρ) (hdf : FnegFrameCons ctx s.frame)
    (hbody : s.frame.body = ⟨[dst], .float .fma ty [x, y, z]⟩ :: rest)
    {vx vy vz : BitVec ty.width}
    (hargs : s.frame.getMany [x, y, z] = .ok [⟨ty, vx⟩, ⟨ty, vy⟩, ⟨ty, vz⟩]) :
    ∃ mi r out, st'.emitted = st.emitted.push mi ∧
      PRun F isem [mi] ρ (upd ρ st.nextVreg out) ∧ VHolds ⟨ty, r⟩ out ∧
      Clif.StepFma env cp s (Clif.continueWith s rest [dst] [⟨ty, r⟩] s.mem) := by
  obtain ⟨va, vb, vc, hx, hy, hz, eq⟩ := getMany_three hargs
  cases eq
  have folded {j j₀ : Nat} {b : BitVec ty.width} (hd : NegSrc ctx true j j₀)
      (hv : s.frame.regs j = some ⟨ty, b⟩) :
      Clif.FSem.lift1 IEEE.neg ty b = some ((ρ j₀).setWidth ty.width) := by
    obtain ⟨v₀, hv₀, hb⟩ := hdf hd hv
    exact hb.trans (congrArg some (hvals _ _ hv₀).symm)
  refine fmaRule3_step_of_emit_bits hctx hR hwidth ho hemit hbody hargs (hvals _ _ hx)
    (folded hy0 hy) ?_
  cases hg : negA o
  · simp only [hg, Bool.false_eq_true, ite_false] at ha ⊢
    obtain rfl : a = z := ha
    exact hvals _ _ hz
  · simp only [hg, ite_true] at ha ⊢
    exact folded ha hz

/-- Local refinement for either actual priority-3 helper branch. The addend is unchanged for
`rule_lower_633`; for `rule_lower_635` it is the operand of the `fneg` matched by the root. -/
theorem fmaRule3_step {p : Program} (hp : Data p) {ctx : Ctx} {f : Clif.Function}
    (hctx : CtxInvT f ctx) {cfg : Config} (hc : cfg.checkOverlap = false)
    {F : BitVec 64 → Prop} {isem : Sem} (hR : Refines F isem) {env : Clif.Env} {cp : Clif.Program}
    {s : Clif.State} {rest : List Clif.Stmt} {ty : Clif.Ty} {w x y z a dst : Nat}
    (hwidth : (ty = .f32 ∧ w = 32) ∨ (ty = .f64 ∧ w = 64))
    {rule : Rule} {o : FPUOp3}
    (branch : (rule = rule_lower_633 ∧ o = .mSub) ∨ (rule = rule_lower_635 ∧ o = .nMAdd))
    (ha : NegSrc ctx (negA o) z a)
    {m n : Nat} {st st1 st' : LState × Array RuleId} {e : Interp.Env V} {v : V}
    (hm : (matchRule p (sem ctx) cfg (m + 20) rule
      [.ty (.float w), .value x, .value y, .value a]).run st = .ok (some e, st1))
    (he : (evalExpr p (sem ctx) cfg (n + 120) rule.rhs e).run st1 = .ok (some v, st'))
    {ρ : Nat → CV} (hvals : ValsHeld s.frame ρ) (hdf : FnegFrameCons ctx s.frame)
    (hbody : s.frame.body = ⟨[dst], .float .fma ty [x, y, z]⟩ :: rest)
    {vx vy vz : BitVec ty.width}
    (hargs : s.frame.getMany [x, y, z] = .ok [⟨ty, vx⟩, ⟨ty, vy⟩, ⟨ty, vz⟩]) :
    ∃ y0, FnegDef ctx y y0 ∧ Fpu3Res ctx o w x y0 a st.1 st'.1 v ∧
      ∃ mi r out, st'.1.emitted = st.1.emitted.push mi ∧
        PRun F isem [mi] ρ (upd ρ st.1.nextVreg out) ∧ VHolds ⟨ty, r⟩ out ∧
        Clif.StepFma env cp s (Clif.continueWith s rest [dst] [⟨ty, r⟩] s.mem) := by
  have hw : w = 32 ∨ w = 64 := hwidth.imp And.right And.right
  have hex : ∃ y0, FnegDef ctx y y0 ∧ Fpu3Res ctx o w x y0 a st.1 st'.1 v := by
    rcases branch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rule633_fpu3 hp hctx hc hw hm he
    · exact rule635_fpu3 hp hctx hc hw hm he
  have ho : o = .mSub ∨ o = .nMAdd := branch.imp And.right And.right
  obtain ⟨y0, hy0, hfpu⟩ := hex
  exact ⟨y0, hy0, hfpu, fmaRule3_step_of_emit hctx hR hwidth ho (fnegDef_clif hctx hy0) ha hfpu
    hvals hdf hbody hargs⟩

end Backend.Proof
