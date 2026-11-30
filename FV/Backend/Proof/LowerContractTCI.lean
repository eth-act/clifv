import FV.Backend.Proof.LowerContractTC
import FV.Backend.Proof.IselCtlTryIndF

/-!
# The driver's typed `try_call_indirect` calls (#419 slice 3)

`LowerContractTC.lean`'s bridge from the rule family to the driver's calls, for the typed
`try_call_indirect` (`TryIndRulesCorrectTFPR`, `IselCtlTryIndF.lean`):

* `tryIndOkPC_of_rules`, `tryIndOkPC_runTerm`: the backend's `lower_branch` call on a
  `try_call_indirect` of the typed data (`tryCallDataCI`) satisfies `LowerTryOkPC Rd Pc` under the
  indirect-call contract with the site's registers (`IndCallsRefinePR Pc`); `tryIndOkC_runTerm`:
  `LowerTryOkC` under `IndCallsRefine`;
* `TryIndCallsTCI`: every such call `lowerFunction` makes in a context of `f`;
  `tryIndCallsTCI_of_rules` (float-capable contexts, `CtxInvT`, `IndCallsRefine`) and
  `tryIndCallsTCIR_of_rules` (`IndCallsRefinePR`).
-/

namespace Backend.Proof

open Backend Isle Isle.Interp Isle.Aarch64

theorem tryIndOkPC_of_rules {p : Program} (hp : Data p) (hrules : TryIndRulesCorrectTFPR p)
    (hun : TryIndUnmatchableTCI p) {Rd : BitVec 64 → Prop}
    {Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop} {F : BitVec 64 → Prop}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {sigs : List Clif.Signature}
    (hR : Refines F isem) (hMR : MRStable F MR) {sb : Nat} {syms : String → Option Nat}
    (hMem : MemRefinesR Rd F sb syms isem) (hFP : MemRefinesFP Rd F sb isem) {outB : Nat}
    (hout : OutArgsOk F outB MR) (hIstk : IndStack sigs outB)
    (hcr : IndCallsRefinePR Pc env sigs MR isem)
    {f : Clif.Function} {ctx : Ctx} (hctx : CallCtxT f ctx) {ti : Nat} {callee : Nat}
    {args : List Nat} {et : Clif.ExnTable} {data : V} {sig : Clif.Signature}
    {items : List (Option Nat)} {targets : List Label} {info : TryInfo} {lo st1 : LState}
    (hd : tryCallDataCI f (.tryCallIndirect callee args et) = .ok data) (hcal : IntPos ctx callee)
    (he : exnTableOpndC f et = .ok (sig, items)) (hsig : sig ∈ sigs)
    (hi : ctx.insts[ti]? = some ⟨data, [], [], none⟩) (hinfo : tryInfoOf sig items targets = some info)
    (htr : tryRegsOfC sig lo = some (ctx.tryRegs, st1)) (hvb : ValsBelow ctx lo)
    {cfg : Config} (hco : cfg.checkOverlap = false) {n : Nat}
    (hn : 1002 + (p.rulesOf TId.lower_branch).length ≤ n) {ty : TypeId} {st : LState}
    {tr : Array RuleId} {out : V} {st' : LState} {tr' : Array RuleId}
    (hst : st1.nextVreg ≤ st.nextVreg)
    (h : (applyTerm p (sem ctx) cfg (n + 1) ty TId.lower_branch [.inst ti, .labels targets]).run
      (st, tr) = .ok (some out, (st', tr'))) :
    ∃ ms, st'.emitted = st.emitted ++ ms.toArray ∧
      LowerTryOkPC Rd Pc isem MR env cp ctx (.callIndirect et.sig callee args) info st st' ms := by
  change 1002 + (p.rulesOf 687).length ≤ n at hn
  obtain ⟨r, pre0, post0, hsplit, hpre0, m, env', s1, st2, tr2, hmn, hmatch, heval, hs⟩ :=
    applyTerm_internal_some_first hco hp.t687 term_687_kind rfl h
  have hr : r ∈ p.rulesOf TId.lower_branch := by
    change r ∈ p.rulesOf 687; rw [hsplit]; simp
  have hfirst : ∀ pre post, p.rulesOf TId.lower_branch = pre ++ r :: post → ∀ r' ∈ pre,
      ∃ m', 1000 ≤ m' ∧ ∃ s', (matchRule p (sem ctx) cfg m' r' [.inst ti, .labels targets]).run
        (st, tr) = .ok (none, s') := by
    intro pre post hsp r' hr'
    have hnd : (pre0 ++ r :: post0).Nodup := hsplit ▸ lower_branch_rules_nodup hp
    have hpre := prefix_unique_of_nodup hnd (hsplit.symm.trans hsp)
    subst hpre
    obtain ⟨m', hm', s', h'⟩ := hpre0 r' hr'
    exact ⟨m', by omega, s', h'⟩
  simp only [Prod.mk.injEq] at hs
  rw [← hs.1] at heval
  cases hroot : tryIndRootRule r
  · exact absurd hmatch
      (hun r hr hroot ctx f ti callee args et data targets hd hi cfg m (st, tr) env' s1)
  · exact hrules Rd Pc F isem MR env cp sigs sb syms outB hR hMR hMem hFP hout hIstk hcr r hr
      hroot f ctx hctx ti callee args et data sig items targets info lo st1 hd hcal he hsig hi hinfo
      htr hvb cfg hco m n st tr env' s1 out st' tr2 (by omega) (by omega) hst hfirst hmatch heval

set_option maxRecDepth 20000 in
/-- `tryIndOkPC_of_rules` for the exported program and the backend's call on a typed
`try_call_indirect`. -/
theorem tryIndOkPC_runTerm {Rd : BitVec 64 → Prop}
    {Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop}
    {F : BitVec 64 → Prop} {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program}
    {sigs : List Clif.Signature} (hR : Refines F isem) (hMR : MRStable F MR) {sb : Nat}
    {syms : String → Option Nat} (hMem : MemRefinesR Rd F sb syms isem)
    (hFP : MemRefinesFP Rd F sb isem) {outB : Nat}
    (hout : OutArgsOk F outB MR) (hIstk : IndStack sigs outB)
    (hcr : IndCallsRefinePR Pc env sigs MR isem)
    {f : Clif.Function} {ctx : Ctx} (hctx : CallCtxT f ctx) {ti : Nat} {callee : Nat}
    {args : List Nat} {et : Clif.ExnTable} {data : V} {sig : Clif.Signature}
    {items : List (Option Nat)} {targets : List Label} {info : TryInfo} {lo st1 : LState}
    (hd : tryCallDataCI f (.tryCallIndirect callee args et) = .ok data) (hcal : IntPos ctx callee)
    (he : exnTableOpndC f et = .ok (sig, items)) (hsig : sig ∈ sigs)
    (hi : ctx.insts[ti]? = some ⟨data, [], [], none⟩) (hinfo : tryInfoOf sig items targets = some info)
    (htr : tryRegsOfC sig lo = some (ctx.tryRegs, st1)) (hvb : ValsBelow ctx lo)
    {st : LState} {out : V} {st' : LState} {tr : List RuleId} (hst : st1.nextVreg ≤ st.nextVreg)
    (h : runTerm ctx "lower_branch" [.inst ti, .labels targets] st = .ok (some out, st', tr)) :
    ∃ ms, st'.emitted = st.emitted ++ ms.toArray ∧
      LowerTryOkPC Rd Pc isem MR env cp ctx (.callIndirect et.sig callee args) info st st' ms := by
  unfold runTerm Interp.run at h
  rw [program_termByName_lower_branch] at h
  dsimp only at h
  cases ha : (applyTerm program (sem ctx) {} 1000000 T.lower_branch.ret T.lower_branch.id
      [.inst ti, .labels targets]).run (st, #[]) with
  | error e => rw [ha] at h; cases h
  | ok q =>
    obtain ⟨v, st2, tr2⟩ := q
    rw [ha] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    injection h with h
    injection h with h1 h2
    subst h1
    injection h2 with h2 _
    subst h2
    have hlen : (program.rulesOf TId.lower_branch).length ≤ 1000 := by
      rw [show TId.lower_branch = 687 from rfl, data_program.r687]; decide
    obtain ⟨ms, h1, h2⟩ := tryIndOkPC_of_rules data_program tryIndRulesCorrectTFPR_program
      tryIndUnmatchableTCI_program hR hMR hMem hFP hout hIstk hcr hctx hd hcal he hsig hi hinfo
      htr hvb rfl (by omega) hst ha
    exact ⟨ms, by simpa using h1, h2⟩

/-- `tryIndOkPC_runTerm` under the unpinned indirect-call contract (`LowerTryOkC`). -/
theorem tryIndOkC_runTerm
    {F : BitVec 64 → Prop} {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program}
    {sigs : List Clif.Signature} (hR : Refines F isem) (hMR : MRStable F MR) {sb : Nat}
    {syms : String → Option Nat} (hMem : MemRefines F sb syms isem)
    (hFP : MemRefinesFP (fun _ => True) F sb isem) {outB : Nat}
    (hout : OutArgsOk F outB MR) (hIstk : IndStack sigs outB) (hcr : IndCallsRefine env sigs MR isem)
    {f : Clif.Function} {ctx : Ctx} (hctx : CallCtxT f ctx) {ti : Nat} {callee : Nat}
    {args : List Nat} {et : Clif.ExnTable} {data : V} {sig : Clif.Signature}
    {items : List (Option Nat)} {targets : List Label} {info : TryInfo} {lo st1 : LState}
    (hd : tryCallDataCI f (.tryCallIndirect callee args et) = .ok data) (hcal : IntPos ctx callee)
    (he : exnTableOpndC f et = .ok (sig, items)) (hsig : sig ∈ sigs)
    (hi : ctx.insts[ti]? = some ⟨data, [], [], none⟩) (hinfo : tryInfoOf sig items targets = some info)
    (htr : tryRegsOfC sig lo = some (ctx.tryRegs, st1)) (hvb : ValsBelow ctx lo)
    {st : LState} {out : V} {st' : LState} {tr : List RuleId} (hst : st1.nextVreg ≤ st.nextVreg)
    (h : runTerm ctx "lower_branch" [.inst ti, .labels targets] st = .ok (some out, st', tr)) :
    ∃ ms, st'.emitted = st.emitted ++ ms.toArray ∧
      LowerTryOkC isem MR env cp ctx (.callIndirect et.sig callee args) info st st' ms := by
  obtain ⟨ms, h1, h2⟩ := tryIndOkPC_runTerm (Rd := fun _ => True) (Pc := fun _ _ _ _ => True)
    hR hMR (memRefinesR_of hMem) hFP hout hIstk (hcr.toP _).toPR hctx hd hcal he hsig hi hinfo
    htr hvb hst h
  exact ⟨ms, h1, h2.toOk⟩

end Backend.Proof

namespace Backend.Proof.Driver

open Backend Backend.Proof

/-- Every `lower_branch` call `lowerFunction` makes on a `try_call_indirect` of the typed data
(`tryCallDataCI`) of `f` in context `ctx`, its callee in an integer position, satisfies
`LowerTryOkC` (`TryIndCallsT` for the typed data). -/
def TryIndCallsTCI {W : Type} (f : Clif.Function) (ctx : Ctx) (sem : ISem CV W) (MR : MemRelTW W)
    (env : Clif.Env) (p : Clif.Program) (sigs : List Clif.Signature) : Prop :=
  ∀ ti callee args et data sig items targets info trs lo st1 out st' tr,
    tryCallDataCI f (.tryCallIndirect callee args et) = .ok data → IntPos ctx callee →
    exnTableOpndC f et = .ok (sig, items) → sig ∈ sigs →
    ctx.insts[ti]? = some ⟨.op .unit, [], [], none⟩ →
    tryInfoOf sig items targets = some info → tryRegsOfC sig lo = some (trs, st1) →
    ValsBelow ctx lo →
    runTerm (tryCtx ctx ti data trs) "lower_branch" [.inst ti, .labels targets]
      { st1 with emitted := #[] } = .ok (some out, st', tr) →
    LowerTryOkC sem MR env p (tryCtx ctx ti data trs) (.callIndirect et.sig callee args) info
      { st1 with emitted := #[] } st' st'.emitted.toList

/-- **From the proven typed `try_call_indirect` family to the driver's typed `try_call_indirect`
calls** in a float-capable context (under the indirect-call contract for the signatures `sigs`,
the memory forms with the float accesses' `MemRefinesFP`, and an outgoing area that holds their
stack arguments). -/
theorem tryIndCallsTCI_of_rules {F : BitVec 64 → Prop} {sem : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {ctx : Ctx}
    {sigs : List Clif.Signature} (hR : Refines F sem)
    (hMR : MRStable F MR) {sb : Nat} {syms : String → Option Nat} (hMem : MemRefines F sb syms sem)
    (hFP : MemRefinesFP (fun _ => True) F sb sem)
    {outB : Nat} (hout : OutArgsOk F outB MR) (hIstk : IndStack sigs outB)
    (hcr : IndCallsRefine env sigs MR sem)
    (hctx : CtxInvT f ctx) : TryIndCallsTCI f ctx sem MR env p sigs := by
  intro ti callee args et data sig items targets info trs lo st1 out st' tr hd hcal he hsig hph
    hinfo hregs hvb hrun
  have hctx' := callCtxT_tryCtx hctx hph data trs
  have hi : (tryCtx ctx ti data trs).insts[ti]? = some ⟨data, [], [], none⟩ :=
    termCtx_insts_self hph data
  have hregs' : tryRegsOfC sig lo = some ((tryCtx ctx ti data trs).tryRegs, st1) := hregs
  have hvb' : ValsBelow (tryCtx ctx ti data trs) lo := hvb
  have hcal' : IntPos (tryCtx ctx ti data trs) callee := hcal
  obtain ⟨ms, hem, hok⟩ := tryIndOkC_runTerm hR hMR hMem hFP hout hIstk hcr hctx' hd hcal' he hsig
    hi hinfo hregs' hvb' (st := { st1 with emitted := #[] }) (Nat.le_refl _) hrun
  have : ms = st'.emitted.toList := by
    simp only [Array.empty_append] at hem; rw [hem, List.toList_toArray]
  rw [← this]; exact hok

/-- **`tryIndCallsTCI_of_rules` under the indirect-call contract with the site's registers**
(`IndCallsRefinePR`, #753's register-guarded semantics). -/
theorem tryIndCallsTCIR_of_rules {F : BitVec 64 → Prop} {sem : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {ctx : Ctx}
    {sigs : List Clif.Signature} (hR : Refines F sem)
    (hMR : MRStable F MR) {sb : Nat} {syms : String → Option Nat} (hMem : MemRefines F sb syms sem)
    (hFP : MemRefinesFP (fun _ => True) F sb sem)
    {outB : Nat} (hout : OutArgsOk F outB MR) (hIstk : IndStack sigs outB)
    (hcr : IndCallsRefinePR (fun _ _ _ _ => True) env sigs MR sem)
    (hctx : CtxInvT f ctx) : TryIndCallsTCI f ctx sem MR env p sigs := by
  intro ti callee args et data sig items targets info trs lo st1 out st' tr hd hcal he hsig hph
    hinfo hregs hvb hrun
  have hctx' := callCtxT_tryCtx hctx hph data trs
  have hi : (tryCtx ctx ti data trs).insts[ti]? = some ⟨data, [], [], none⟩ :=
    termCtx_insts_self hph data
  have hregs' : tryRegsOfC sig lo = some ((tryCtx ctx ti data trs).tryRegs, st1) := hregs
  have hvb' : ValsBelow (tryCtx ctx ti data trs) lo := hvb
  have hcal' : IntPos (tryCtx ctx ti data trs) callee := hcal
  obtain ⟨ms, hem, hok⟩ := tryIndOkPC_runTerm (Rd := fun _ => True) (Pc := fun _ _ _ _ => True)
    hR hMR (memRefinesR_of hMem) hFP hout hIstk hcr hctx' hd hcal' he hsig hi hinfo hregs' hvb'
    (st := { st1 with emitted := #[] }) (Nat.le_refl _) hrun
  have : ms = st'.emitted.toList := by
    simp only [Array.empty_append] at hem; rw [hem, List.toList_toArray]
  rw [← this]; exact hok.toOk

end Backend.Proof.Driver
