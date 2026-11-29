import FV.Backend.Proof.IselCtlTryF
import FV.Backend.Proof.IselContractPR

/-!
# Family Ctl over float-capable contexts: `try_call_indirect` with `f32`/`f64` (#419 slice 3)

`rule_lower_2561` (`try_call_indirect`, `blr` of the callee value's register, rule id 1036) of
`lower_branch` on float-capable contexts (`CallCtxT`), for every signature the typed data
`tryCallDataCI` accepts (`exnTableOpndC`: `f32`/`f64` parameters and returns), not only integer
ones (`IselCtlTryInd`'s `TryIndRuleOkP` takes the integer data `tryCallData`, `exnTableOpnd`,
integer arguments and `tryRegsOf`). The proof is `IselCtlTryInd`'s with `IselCtlTryF`'s typed
pieces, as Cranelift's aarch64 lowering does it (`gen_call_args`, `gen_try_call_rets`):

* each argument is passed in its value's vreg, of the value's class, at the location
  `sigArgLocs` gives its parameter (x0..x7 / v0..v7, then the outgoing area with `str s`/`str d`
  for a float, `argsAt_after_storesC`);
* each return gets a fresh vreg of its class (`tryRegsOfC`), the payload registers x0, x1 that are
  not return registers fresh integer vregs;
* the target is the callee value's vreg, an integer position (`IntPos`).

The callee contract is the class-agnostic `IndCallsRefineP` (`ArgsAt`), or with the site's
registers `IndCallsRefinePR` (`IselContractPR`; the emitted site has the registers of its
signature, `siteRegsR_tryC`); the rule is proven once, under `IndCallsRefinePR`.

Results: `TryIndRuleOkTFP`, `TryIndRulesCorrectTFP`, `tryIndRulesCorrectTFP_program`,
`TryIndRulesCorrectTFPR`, `tryIndRulesCorrectTFPR_program`, and `TryIndUnmatchableTCI` /
`tryIndUnmatchableTCI_program` (no other rule of `lower_branch` matches a `try_call_indirect` of
the typed data).
-/

namespace Backend.Proof

open Backend Isle Isle.Interp Isle.Aarch64

set_option maxRecDepth 20000

/-! ## The family -/

/-- `TryIndRuleOkTP` over the call facts of float-capable contexts (`CallCtxT`) for
`try_call_indirect`s of any signature the typed data accepts (`tryCallDataCI`, `exnTableOpndC`,
`tryRegsOfC`), with the typed contract; the callee in an integer position. -/
def TryIndRuleOkTFP (Rd : BitVec 64 → Prop)
    (Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop) (isem : Sem) (MR : MemRelT)
    (env : Clif.Env) (cp : Clif.Program) (sigs : List Clif.Signature) (p : Program) (r : Rule) :
    Prop :=
  ∀ (f : Clif.Function) (ctx : Ctx), CallCtxT f ctx →
  ∀ (ti : Nat) (callee : Nat) (args : List Nat) (et : Clif.ExnTable) (data : V)
    (sig : Clif.Signature) (items : List (Option Nat)) (targets : List Label) (info : TryInfo)
    (lo st1 : LState),
  tryCallDataCI f (.tryCallIndirect callee args et) = .ok data → IntPos ctx callee →
  exnTableOpndC f et = .ok (sig, items) → sig ∈ sigs →
  ctx.insts[ti]? = some ⟨data, [], [], none⟩ → tryInfoOf sig items targets = some info →
  tryRegsOfC sig lo = some (ctx.tryRegs, st1) → ValsBelow ctx lo →
  ∀ (cfg : Config), cfg.checkOverlap = false →
  ∀ (m n : Nat) (st : LState) (tr : Array RuleId) (env' : Interp.Env V) (s1 : LState × Array RuleId)
    (out : V) (st' : LState) (tr' : Array RuleId), 1000 ≤ m → 1000 ≤ n →
    st1.nextVreg ≤ st.nextVreg →
    (∀ pre post, p.rulesOf TId.lower_branch = pre ++ r :: post → ∀ r' ∈ pre, ∃ m', 1000 ≤ m' ∧
      ∃ s', (matchRule p (sem ctx) cfg m' r' [.inst ti, .labels targets]).run (st, tr) =
        .ok (none, s')) →
    (matchRule p (sem ctx) cfg m r [.inst ti, .labels targets]).run (st, tr) =
      .ok (some env', s1) →
    (evalExpr p (sem ctx) cfg n r.rhs env').run s1 = .ok (some out, (st', tr')) →
    ∃ ms, st'.emitted = st.emitted ++ ms.toArray ∧
      LowerTryOkPC Rd Pc isem MR env cp ctx (.callIndirect et.sig callee args) info st st' ms

/-- **The `try_call_indirect` root of `lower_branch` over float-capable contexts, for every
signature of the typed data, with pinned calls**: `TryIndRulesCorrectTP` with `f32`/`f64`
arguments and returns (the float stack-argument stores under `MemRefinesFP`). -/
def TryIndRulesCorrectTFP (p : Program) : Prop :=
  ∀ (Rd : BitVec 64 → Prop) (Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop)
    (F : BitVec 64 → Prop) (isem : Sem) (MR : MemRelT) (env : Clif.Env) (cp : Clif.Program)
    (sigs : List Clif.Signature) (sb : Nat) (syms : String → Option Nat) (outB : Nat),
    Refines F isem → MRStable F MR → MemRefinesR Rd F sb syms isem → MemRefinesFP Rd F sb isem →
    OutArgsOk F outB MR → IndStack sigs outB → IndCallsRefineP Pc env sigs MR isem →
    ∀ r ∈ p.rulesOf TId.lower_branch, tryIndRootRule r = true →
      TryIndRuleOkTFP Rd Pc isem MR env cp sigs p r

/-- `TryIndRulesCorrectTFP` with `IndCallsRefinePR` (the indirect clauses only at sites with the
registers of the site's signature). -/
def TryIndRulesCorrectTFPR (p : Program) : Prop :=
  ∀ (Rd : BitVec 64 → Prop) (Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop)
    (F : BitVec 64 → Prop) (isem : Sem) (MR : MemRelT) (env : Clif.Env) (cp : Clif.Program)
    (sigs : List Clif.Signature) (sb : Nat) (syms : String → Option Nat) (outB : Nat),
    Refines F isem → MRStable F MR → MemRefinesR Rd F sb syms isem → MemRefinesFP Rd F sb isem →
    OutArgsOk F outB MR → IndStack sigs outB → IndCallsRefinePR Pc env sigs MR isem →
    ∀ r ∈ p.rulesOf TId.lower_branch, tryIndRootRule r = true →
      TryIndRuleOkTFP Rd Pc isem MR env cp sigs p r

/-- A value in an integer position has the integer class. -/
theorem valClassOf_int_of_intPos {c : Ctx} {x : Nat} (h : IntPos c x) : valClassOf c x = .int := by
  unfold valClassOf
  cases ht : c.valueType? x with
  | none => rfl
  | some t => simp [valClass_of_eCTys (h t ht)]

/-! ## The call of a typed `try_call_indirect` -/

theorem try_ind_lowerTryOkTF {Rd F : BitVec 64 → Prop}
    {Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop} {isem : Sem} {MR : MemRelT}
    {env : Clif.Env} {cp : Clif.Program} {sb : Nat} {syms : String → Option Nat}
    (hMR : MRStable F MR) (hMem : MemRefinesR Rd F sb syms isem) (hFP : MemRefinesFP Rd F sb isem)
    {outB : Nat} (hout : OutArgsOk F outB MR)
    {sigs : List Clif.Signature} (hCR : IndCallsRefinePR Pc env sigs MR isem)
    {f : Clif.Function} {ctx : Ctx} (hfunc : ctx.func = f) {callee : Nat} {args : List Nat}
    {et : Clif.ExnTable} {sig : Clif.Signature} (hsd : f.sigDecls.lookup et.sig = some sig)
    (hin : sig ∈ sigs) (hso : SigStackOk sig outB) {bytes : List Nat}
    (hb : sigParamBytes sig = .ok bytes) {locs : List ArgLoc} {S : Nat}
    (hl : sigArgLocs sig = .ok (locs, S)) {info : TryInfo}
    (hrets : info.rets ≤ sig.returns.length) {b : Nat} {ps fp : List Reg}
    (hps : ps.length = (sig.returns.map retClass).length)
    (hps0 : retRegsC (sig.returns.map retClass) 0 0 = some ps)
    (htr : ctx.tryRegs.1 = (sig.returns.map retClass).zipIdx.map fun q => Reg.vreg (b + q.2) q.1)
    (hdefs : ∀ d ∈ (outDefsC b (ps ++ fp) (sig.returns.map retClass ++
      List.replicate fp.length .int)).map (·.2.1), ∃ c, Reg.vreg d c ∈ tryDefRegs ctx)
    {st st' : LState} (hst' : st'.nextVreg = st.nextVreg) :
    LowerTryOkPC Rd Pc isem MR env cp ctx (.callIndirect et.sig callee args) info st st'
      ((stackEnts ((locs.zip args).zip bytes)).map (argStoreC (valClassOf ctx)) ++
        [.call ⟨.reg (.vreg callee .int),
          argPairsC (liftC (valClassOf ctx) (regPairsOf ((locs.zip args).zip bytes))),
          callDefsC (outDefsC b (ps ++ fp) (sig.returns.map retClass ++
            List.replicate fp.length .int))⟩]) := by
  refine ⟨by omega, ⟨(stackEnts ((locs.zip args).zip bytes)).map (argStoreC (valClassOf ctx)), _,
    rfl, ?_, fun d hd => ?_⟩, ?_⟩
  · intro m hm d hd
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hm
    simp [vdefs_argStoreC] at hd
  · rw [vdefs_call_regC] at hd
    exact hdefs d hd
  · intro fr cm ρ w hfr hvh hdfg hmr _ hpin
    split
    · rename_i rvals cm' hO
      obtain ⟨declared, x, vals, name, g, hd, hcv, hvals, hsym, hg, hsg, hty, hgo, hrty⟩ :=
        Driver.instOutcome_callIndirect_ok hO
      have hd0 := hd
      rw [hfr, hfunc, hsd] at hd
      cases hd
      have hpc := hpin.2 et.sig callee args sig x vals name g rvals cm' rfl hd0 hcv hvals hsym hg
        hgo hty
      have hrN : rvals.length = sig.returns.length := by
        have := congrArg List.length hrty; simpa [Clif.AbiParam.tys] using this
      obtain ⟨hlen, hvx⟩ := getMany_ok hvals
      obtain ⟨w1, hrun1, hmr1, hargsAt⟩ := argsAt_after_storesC hMR hMem hFP hout hso hb hl hty
        hlen.symm (valClassOf ctx) (fun j v x hv hx => hvh x v (hvx j x v hx hv))
        (argClasses_of_frame_sig hdfg hvals hty hso.2) hmr
      have hdl : (callDefsC (outDefsC b (ps ++ fp) (sig.returns.map retClass ++
          List.replicate fp.length .int))).length = sig.returns.length + fp.length := by
        rw [callDefsC, List.length_map, outDefsC_app_length b hps, List.length_map]
      have hlo : lo64 (ρ callee) = BitVec.ofNat 64 x.toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact lo64_of_vholds (hvh callee _ (frame_get_regs hcv))
      obtain ⟨-, htry⟩ := hCR
      obtain ⟨outs, w', hi, hol, hro, hmr'⟩ := htry sig hin name g fr.slots cm w1 x.toNat
        (.vreg callee .int)
        (argPairsC (liftC (valClassOf ctx) (regPairsOf ((locs.zip args).zip bytes))))
        (callDefsC (outDefsC b (ps ++ fp) (sig.returns.map retClass ++
          List.replicate fp.length .int))) info (ρ callee)
        ((regPairsOf ((locs.zip args).zip bytes)).map (ρ ·.1)) vals rvals cm' hg hsg hsym hlo
        (by rw [hdl]; omega) hrets (hargsAt w1 (SameWorldNF.refl F w1)) hmr1 hpc hgo hrN hty
        (siteRegsR_tryC hl hb (args_length_of hlen hty) _ hps0 _ _)
      rw [← liftC_vals (valClassOf ctx)] at hi
      have hol' : outs.length = (outDefsC b (ps ++ fp) (sig.returns.map retClass ++
          List.replicate fp.length .int)).length := by
        rw [hol, callDefsC, List.length_map]
      rw [tryFix_append]
      refine ⟨?_, _, _, _, _, _, outs, w',
        seqRun_append_fall_stop isem hrun1 (seqRun_tryCall_regC hi hol'), by simp,
        fun j r v hr hv => ?_, hmr'⟩
      · intro mi hmi u hu
        rcases List.mem_append.mp hmi with hmi | hmi
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmi
          rw [vuseNums_argStoreC, List.mem_singleton] at hu
          subst hu
          exact .inr (usesOk_args hvals _ (map_zip_args (mem_args_of_stackEnts he)))
        · simp only [List.mem_singleton] at hmi
          subst hmi
          rw [vuseNums_call_regC, liftC_fst] at hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact .inr (by rw [frame_get_regs hcv]; rfl)
          · exact .inr (usesOk_args hvals u (map_zip_args (mem_args_of_regPairs hu)))
      · obtain ⟨c, hc, rfl⟩ := tryRetsC_get htr hr
        refine ⟨b + j, c, rfl, ?_⟩
        rw [vdefUpd_call_regC]
        exact retsHeld_tryC hps (by rw [hol, hdl, List.length_map]) hro hv hc
    · trivial

set_option maxHeartbeats 20000000 in
/-- **`try_call_indirect` by `blr`** (`rule_lower_2561`) over float-capable contexts, any
signature of the typed data. -/
theorem try_ind_ruleOkTF {p : Program} (hp : Data p) (hpT : TryData p) (hpI : IndData p)
    (hpJ : TryIndData p) {Rd F : BitVec 64 → Prop}
    {Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop} {isem : Sem} {MR : MemRelT}
    {env : Clif.Env} {cp : Clif.Program} (hMR : MRStable F MR) {sb : Nat}
    {syms : String → Option Nat} (hMem : MemRefinesR Rd F sb syms isem)
    (hFP : MemRefinesFP Rd F sb isem) {outB : Nat} (hout : OutArgsOk F outB MR)
    {sigs : List Clif.Signature} (hIstk : IndStack sigs outB)
    (hCR : IndCallsRefinePR Pc env sigs MR isem) :
    TryIndRuleOkTFP Rd Pc isem MR env cp sigs p rule_lower_2561 := by
  intro f ctx hctx ti callee args et data sig items targets info lo st1 hd hcal he hsig hi hinfo htr
    hvb cfg hc m n st tr env' s1 out st' tr' hm hn hst _ hmatch heval
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 100 := ⟨m - 100, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 100 := ⟨n - 100, by omega⟩
  have kC := fun n (hn : 30 ≤ n) i s v s' h => call_ind_impl_ok hp (ctx := ctx) hc (n := n) (i := i)
    (s := s) (v := v) (s' := s') hn h
  have kE := fun n (hn : 30 ≤ n) i s v s' h => emit_side_effect_inst_ok hp (ctx := ctx) hc (n := n)
    (i := i) (s := s) (v := v) (s' := s') hn h
  rw [tryCallDataCI_ind_eq he] at hd
  cases hd
  obtain ⟨ps0, hps0, htr1, hD, -⟩ := tryRegsOfC_defs htr
  cases hp
  obtain ⟨t300, t302, t2297, t2474⟩ := hpT
  obtain ⟨t196, t2293, t2454⟩ := hpI
  obtain ⟨t266, t2298, t2475⟩ := hpJ
  ctl_inv [*, rule_lower_2561, ext_value_slice_unwrap_iff, ext_exception_sig_iff, ctor_abi_sig_iff,
    ctor_try_call_info_iff, ctor_gen_try_call_rets_iffC, ctor_put_in_reg_iff] at hmatch heval
  simp only [hi, Option.some.injEq] at *
  isel_destruct; subst_vars
  repeat (isel_inv_simp [ext_value_slice_unwrap_iff, ext_exception_sig_iff, ctor_abi_sig_iff,
    ctor_try_call_info_iff, ctor_gen_try_call_rets_iffC, ext_value_list_slice_iff,
    ctor_put_in_regs_vec_iff, ctor_put_in_reg_iff] at * <;> isel_destruct <;> subst_vars)
  have hti' := ‹tryInfoOf sig items targets = some _›
  rw [hinfo] at hti'
  cases hti'
  obtain ⟨bytes, hb⟩ := ctor_gen_call_args_bytes ‹externCtor ctx T.gen_call_args _ _ = _›
  obtain ⟨locs, S, hl⟩ := ctor_gen_call_args_locs ‹externCtor ctx T.gen_call_args _ _ = _›
  have hrs := mapM_valueRegC hctx ‹List.mapM ctx.valueReg? args = some _›
  subst hrs
  have htgt := hctx.valueReg _ _ ‹ctx.valueReg? callee = some _›
  rw [valClassOf_int_of_intPos hcal] at htgt
  subst htgt
  simp only [ctor_gen_call_args_genC _ _ _ (valClassOf ctx) hb hl, mapM_single_map,
    Option.some.injEq, exists_eq_left'] at *
  isel_destruct; subst_vars
  try (simp only [ctor_gen_try_call_rets_iffC] at *; isel_destruct; subst_vars)
  simp only [ctor_gen_call_ind_info_gen _ _ _ _ _ _ hl, Option.some.injEq] at *
  isel_destruct; subst_vars
  have hps := retRegsC_lengthC _ _ _ hps0
  have h639 := ‹ApplyInternal _ _ _ _ 46 639 _ _ _ _›
  obtain ⟨hs1, rfl⟩ := kC _ (by omega) _ _ _ _ h639
  have h242 := ‹ApplyInternal _ _ _ _ 13 242 _ _ _ _›
  obtain ⟨mi, hmi, hs2, -⟩ := kE _ (by omega) _ _ _ _ h242
  rw [ofV_callInd] at hmi
  cases hmi
  have hpsq := ‹retRegsC _ 0 0 = some _›
  rw [hps0] at hpsq
  cases hpsq
  rw [hD] at hs2
  simp only at hs1 hs2
  refine ⟨_, ?_, try_ind_lowerTryOkTF hMR hMem hFP hout hCR hctx.func (exnTableOpndC_sig he) hsig
    (hIstk sig hsig) hb hl (Nat.le_of_eq (tryInfoOf_rets hinfo)) hps (by assumption) htr1
    (tryDefsC_mem hD) (by rw [hs2, hs1]; simp [LState.emit])⟩
  rw [hs2, hs1]; simp [LState.emit]

/-! ## Assembly -/

/-- **`TryIndRulesCorrectTFPR`**: under the indirect-call contract with the site's registers and
the guarded integer and float memory forms, the `try_call_indirect` rule of `lower_branch` (1036)
is correct over float-capable contexts, for every signature of the typed data (`f32`/`f64`
arguments in v0..v7 or on the stack, `f32`/`f64` returns from v0..v7 into fresh float vregs). -/
theorem tryIndRulesCorrectTFPR_program : TryIndRulesCorrectTFPR program := by
  intro Rd Pc F isem MR env cp sigs sb syms outB _ hMR hMem hFP hout hIstk hCR r hr hroot
  simp only [tryIndRootRule, beq_iff_eq] at hroot
  have hnd : ((program.rulesOf TId.lower_branch).map Rule.id).Nodup := by
    rw [show TId.lower_branch = 687 from rfl, data_program.r687]
    decide +kernel
  rw [eq_of_mem_of_rid hnd hr mem_lower_branch_2561 (by rw [hroot]; rfl)]
  exact try_ind_ruleOkTF data_program tryData_program indData_program tryIndData_program hMR hMem
    hFP hout hIstk hCR

/-- **`TryIndRulesCorrectTFP`**: under the pinned indirect-call contract and the guarded integer
and float memory forms, the `try_call_indirect` rule of `lower_branch` (1036) is correct over
float-capable contexts, for every signature of the typed data (`tryIndRulesCorrectTFPR_program`
with `IndCallsRefineP.toPR`). -/
theorem tryIndRulesCorrectTFP_program : TryIndRulesCorrectTFP program :=
  fun Rd Pc F isem MR env cp sigs sb syms outB hR hMR hMem hFP hout hIstk hCR =>
    tryIndRulesCorrectTFPR_program Rd Pc F isem MR env cp sigs sb syms outB hR hMR hMem hFP hout
      hIstk hCR.toPR

/-- No rule of `lower_branch` other than the `try_call_indirect` rule (1036) matches a
`try_call_indirect` of the typed data, in any context. -/
def TryIndUnmatchableTCI (p : Program) : Prop :=
  ∀ r ∈ p.rulesOf TId.lower_branch, tryIndRootRule r = false →
  ∀ (ctx : Ctx) (f : Clif.Function) (ti : Nat) (callee : Nat) (args : List Nat)
    (et : Clif.ExnTable) (data : V) (targets : List Label),
  tryCallDataCI f (.tryCallIndirect callee args et) = .ok data →
  ctx.insts[ti]? = some ⟨data, [], [], none⟩ →
  ∀ (cfg : Config) (m : Nat) (s : LState × Array RuleId) (env' : Interp.Env V)
    (s1 : LState × Array RuleId),
    (matchRule p (sem ctx) cfg m r [.inst ti, .labels targets]).run s ≠ .ok (some env', s1)

theorem tryIndUnmatchableTCI_program : TryIndUnmatchableTCI program := by
  intro r hr hroot ctx f ti callee args et data targets hd hi cfg m s env' s1 hmatch
  have hok := List.all_eq_true.mp lower_branch_tryInd_fmts r hr
  simp only [tryIndFmtOk, hroot, Bool.false_or] at hok
  split at hok
  · rename_i fT hfT
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨hlo, hhi⟩, h1⟩ := hok
    obtain ⟨info, fs, hinfo, hdat⟩ :=
      ruleFmt_match (vs := [.labels targets]) data_program fmtKinds_program hfT hlo hhi hmatch
    rw [hi] at hinfo
    cases hinfo
    obtain ⟨sig, items, he⟩ := tryCallDataCI_ind_spec hd
    rw [tryCallDataCI_ind_eq he] at hd
    cases hd
    simp only [V.data.injEq] at hdat
    omega
  · cases hok

end Backend.Proof
