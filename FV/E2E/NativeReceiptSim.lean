import FV.E2E.GuardedQSelect
import FV.E2E.NativeReceiptReturn

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- Simulation of a checked statement at its finalized offset, including
publishing results through the actual global alias map. The selector-run
premise ties semantic replay evidence to the recorded receipt. -/
theorem NativeCheckedBody.stmt_step {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hb : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {i bi : Nat} {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt))
    (hr : body.state.receipts[i]? = some r)
    (hvb : ValsBelow body.ctx r.before)
    (hrun : runTerm body.ctx "lower" [.inst r.inst] r.before =
      .ok (some (.regsVec r.results), r.after, r.trace))
    (hscope : qMemTraceB body.ctx stmt.inst r.trace = true ∨
      nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results) = true ∨
      ∃ sh fl x, stmt.inst = .bitcast (.vec sh) fl x ∧
        nativeBitcastB fl x r.before r.after (.regsVec r.results) = true)
    (hlo : body.state.alias.size ≤ r.before.nextVreg) (hemp : r.before.emitted = #[])
    {fr fr' : Clif.Frame} {cm cm' : Clif.Mem} {ρ : Nat → CV} {w : Arm.ArmState}
    (hf : fr.func = body.ctx.func) (hd : DFGCons body.ctx fr)
    (hm : MR fr.slots cm w) (hinit : InitIn Rd cm)
    {vals : List Clif.Val} (heval : instOutcome env p fr cm stmt.inst = .ok (vals, cm'))
    (hset : fr.regs.setMany stmt.results vals = some fr'.regs) (hnd : stmt.results.Nodup)
    (hslots : fr'.slots = fr.slots) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    ValsHeld fr (ρ ∘ gn) →
    (∀ x, (fr.regs x).isSome → ¬ (r.before.nextVreg ≤ gn x ∧ gn x < r.after.nextVreg)) →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, r.offset, ρ, w⟩)
      (.run ⟨bi, r.offset + r.after.emitted.size, ρ', w'⟩) ∧
      ValsHeld fr' (ρ' ∘ gn) ∧ MR fr'.slots cm' w' := by
  intro gn hvals hno
  obtain ⟨r', info, vb, hrr, hbi, hi, hic, hresults, halias, hblock, hcode⟩ := body.statement hs
  rw [hr] at hrr
  cases hrr
  obtain ⟨ms, rss, hem, hout, hok⟩ :=
    nativeQStmt_sound (Rd := Rd) (ctx := fn) (env := env) (p := p)
      hb hMR hctx hMRo hi hic hvb hrun hscope
  cases hout
  let g := lowerFunction.resolve body.state.alias (body.state.alias.size + 1)
  have hg : Driver.VRenaming g gn := by
    refine ⟨nativeResolve_vreg _ _, ?_⟩
    intro reg hreal
    cases reg <;> first | rfl | exact False.elim (hreal _ _ rfl)
  rw [hem, hemp, Array.empty_append, List.map_toArray] at hcode
  obtain ⟨ρ', w', hstep, hkeep, hres, hmem⟩ := nativeQFragment_rename_steps hok hdsem hg
    (fun n hn => nativeResolvedNum_outside (Nat.le_trans hlo hn))
    hblock hcode hf hvals hd hno hm hinit heval
  rw [hresults] at hres
  have hpublish := nativeResultFrame_held hkeep hres hset hnd (fun _ _ => rfl)
    (fun j dest src c hdest hsrc => nativeReceiptResolvedAlias halias (hresults.symm ▸ hdest) hsrc)
  exact ⟨ρ', w', by simpa [hem, hemp] using hstep, hpublish, hslots.symm ▸ hmem⟩

/-- The finalized statement simulation follows an actual successful CLIF
small step, not a separately supplied list of results. -/
theorem NativeCheckedBody.stmt_source_step {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hb : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {i bi : Nat} {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt))
    (hr : body.state.receipts[i]? = some r) (hvb : ValsBelow body.ctx r.before)
    (hrun : runTerm body.ctx "lower" [.inst r.inst] r.before =
      .ok (some (.regsVec r.results), r.after, r.trace))
    (hscope : qMemTraceB body.ctx stmt.inst r.trace = true ∨
      nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results) = true ∨
      ∃ sh fl x, stmt.inst = .bitcast (.vec sh) fl x ∧
        nativeBitcastB fl x r.before r.after (.regsVec r.results) = true)
    (hlo : body.state.alias.size ≤ r.before.nextVreg) (hemp : r.before.emitted = #[])
    {s s' : Clif.State} {rest : List Clif.Stmt} {ρ : Nat → CV} {w : Arm.ArmState}
    (hbody : s.frame.body = stmt :: rest) (hpure : pureInst stmt.inst = true)
    (hstep : Clif.step env p s = .next s') (hnd : stmt.results.Nodup)
    (hf : s.frame.func = body.ctx.func) (hd : DFGCons body.ctx s.frame)
    (hm : MR s.frame.slots s.mem w) (hinit : InitIn Rd s.mem) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    ValsHeld s.frame (ρ ∘ gn) →
    (∀ x, (s.frame.regs x).isSome → ¬ (r.before.nextVreg ≤ gn x ∧ gn x < r.after.nextVreg)) →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, r.offset, ρ, w⟩)
      (.run ⟨bi, r.offset + r.after.emitted.size, ρ', w'⟩) ∧
      ValsHeld s'.frame (ρ' ∘ gn) ∧ MR s'.frame.slots s'.mem w' := by
  intro gn hvals hno
  have hnc : ∀ fn args, stmt.inst ≠ .call fn args := by
    intro fn args h
    simp [h, pureInst] at hpure
  have hni : ∀ sig callee args, stmt.inst ≠ .callIndirect sig callee args := by
    intro sig callee args h
    simp [h, pureInst] at hpure
  rw [Clif.step_inst env p s stmt rest hbody hnc hni] at hstep
  cases he : Clif.evalInst s.frame s.mem stmt.inst with
  | trap _ => simp [he] at hstep
  | stuck _ => simp [he] at hstep
  | ok pair =>
    obtain ⟨vals, cm'⟩ := pair
    simp only [he, Clif.StepResult.ofRes_ok, Clif.continueWith] at hstep
    split at hstep
    · rename_i regs hset
      cases hstep
      exact body.stmt_step (env := env) (p := p)
        hb hdsem hMR hctx hMRo hs hr hvb hrun hscope hlo hemp hf hd hm hinit
        ((Driver.instOutcome_of_pure hpure).trans he) hset hnd rfl hvals hno
    · cases hstep

end E2E
