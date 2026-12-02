import FV.Backend.Proof.LowerSim
import FV.E2E.GuardedQSelect
import FV.E2E.NativeReceiptReturn

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- Lift a checked statement contract to the finalized, renamed VCode
fragment and publish its results through the driver's global aliases. -/
theorem NativeCheckedBody.stmt_step_of_contract {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} (body : NativeCheckedBody f) (hdsem : Driver.DriverSem base)
    {i bi : Nat} {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt))
    (hr : body.state.receipts[i]? = some r)
    (hok : LowerInstOkR Rd (nativeQSem F Rd fn base) MR env p body.ctx stmt.inst stmt.results
      r.before r.results r.after r.after.emitted.toList)
    (hlo : body.state.alias.size ≤ r.before.nextVreg)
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
  obtain ⟨r', info, vb, hrr, _, _, _, hresults, halias, hblock, hcode⟩ := body.statement hs
  rw [hr] at hrr
  cases hrr
  let g := lowerFunction.resolve body.state.alias (body.state.alias.size + 1)
  have hg : Driver.VRenaming g gn := by
    refine ⟨nativeResolve_vreg _ _, ?_⟩
    intro reg hreal
    cases reg <;> first | rfl | exact False.elim (hreal _ _ rfl)
  have hcode' : qMemFragmentB vb r.offset (r.after.emitted.toList.map (·.mapRegs g)).toArray = true := by
    simpa only [← List.map_toArray, Array.toArray_toList, g] using hcode
  obtain ⟨ρ', w', hstep, hkeep, hres, hmem⟩ := nativeQFragment_rename_steps hok hdsem hg
    (fun n hn => nativeResolvedNum_outside (Nat.le_trans hlo hn))
    hblock hcode' hf hvals hd hno hm hinit heval
  have hpublish := nativeResultFrame_held hkeep hres hset hnd (fun _ _ => rfl)
    (fun j dest src c hdest hsrc => nativeReceiptResolvedAlias halias (hresults.symm ▸ hdest) hsrc)
  exact ⟨ρ', w', by simpa using hstep, hpublish, hslots.symm ▸ hmem⟩

/-- Simulation of a checked statement at its finalized offset, including
publishing results through the actual global alias map. Only the memory
trace case needs selector provenance; select and bitcast check the code directly. -/
theorem NativeCheckedBody.stmt_step {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hb : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {i bi : Nat} {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt))
    (hr : body.state.receipts[i]? = some r)
    (hvb : ValsBelow body.ctx r.before)
    (hrun : qMemTraceB body.ctx stmt.inst r.trace = true →
      runTerm body.ctx "lower" [.inst r.inst] r.before = .ok (some (.regsVec r.results), r.after, r.trace))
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
  obtain ⟨r', info, _, hrr, _, hi, hic, hresults, _, _, _⟩ := body.statement hs
  rw [hr] at hrr
  cases hrr
  obtain ⟨ms, rss, hem, hout, hok⟩ :=
    nativeQStmt_sound (Rd := Rd) (ctx := fn) (env := env) (p := p)
      hb hMR hctx hMRo hi hic hvb hrun hscope
  cases hout
  rw [hresults] at hok
  apply body.stmt_step_of_contract hdsem hs hr _ hlo hf hd hm hinit heval hset hnd hslots
  simpa [hem, hemp] using hok

def nativeNonCallB : Clif.Inst → Bool
  | .call .. | .callIndirect .. => false
  | _ => true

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
    (hrun : qMemTraceB body.ctx stmt.inst r.trace = true →
      runTerm body.ctx "lower" [.inst r.inst] r.before = .ok (some (.regsVec r.results), r.after, r.trace))
    (hscope : qMemTraceB body.ctx stmt.inst r.trace = true ∨
      nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results) = true ∨
      ∃ sh fl x, stmt.inst = .bitcast (.vec sh) fl x ∧
        nativeBitcastB fl x r.before r.after (.regsVec r.results) = true)
    (hlo : body.state.alias.size ≤ r.before.nextVreg) (hemp : r.before.emitted = #[])
    {s s' : Clif.State} {rest : List Clif.Stmt} {ρ : Nat → CV} {w : Arm.ArmState}
    (hbody : s.frame.body = stmt :: rest) (hnoncall : nativeNonCallB stmt.inst = true)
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
    simp [h, nativeNonCallB] at hnoncall
  have hni : ∀ sig callee args, stmt.inst ≠ .callIndirect sig callee args := by
    intro sig callee args h
    simp [h, nativeNonCallB] at hnoncall
  have hio : instOutcome env p s.frame s.mem stmt.inst = Clif.evalInst s.frame s.mem stmt.inst := by
    cases he : stmt.inst <;> first | rfl | exact (hnc _ _ he).elim | exact (hni _ _ _ he).elim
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
        (hio.trans he) hset hnd rfl hvals hno
    · cases hstep

/-- Compose successful statement fragments within one block using the
checked offsets, including zero-instruction statements. -/
theorem NativeCheckedBody.stmt_sequence {V W : Type} {sem : ISem V W}
    {f : Clif.Function} (body : NativeCheckedBody f) (bi start n entry : Nat)
    (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi)
    (hentry : 0 < n → (r 0).offset = entry)
    (matching : Clif.State → (Nat → V) → W → Prop)
    (step : ∀ j < n, ∀ ρ w, matching (s j) ρ w →
      ∃ ρ' w', Star (VStep body.vcode sem) (.run ⟨bi, (r j).offset, ρ, w⟩)
        (.run ⟨bi, (r j).offset + (r j).after.emitted.size, ρ', w'⟩) ∧
        matching (s (j + 1)) ρ' w')
    (ρ : Nat → V) (w : W) (hm : matching (s 0) ρ w) :
    ∃ ρ' w', Star (VStep body.vcode sem) (.run ⟨bi, entry, ρ, w⟩)
      (.run ⟨bi, if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size,
        ρ', w'⟩) ∧ matching (s n) ρ' w' := by
  have h := body.checked
  simp only [nativeBodyReceiptsB, Bool.and_eq_true] at h
  let stop := fun j => if j = 0 then entry else (r (j - 1)).offset + (r (j - 1)).after.emitted.size
  have aux : ∀ j ≤ n, ∃ ρ' w', Star (VStep body.vcode sem) (.run ⟨bi, entry, ρ, w⟩)
      (.run ⟨bi, stop j, ρ', w'⟩) ∧ matching (s j) ρ' w' := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨ρ, w, .refl _, hm⟩
    | succ j ih =>
      intro hj
      obtain ⟨ρ₁, w₁, hprefix, hmatch⟩ := ih (by omega)
      obtain ⟨ρ', w', hnext, hmatch'⟩ := step j (by omega) ρ₁ w₁ hmatch
      have he : stop j = (r j).offset := by
        cases j with
        | zero => exact (hentry (by omega)).symm
        | succ j =>
          exact Driver.nativeReceiptOffsetsB_sound h.1.2 (hr j (by omega))
            (by simpa [Nat.add_assoc] using hr (j + 1) (by omega))
            ((hblock j (by omega)).trans (hblock (j + 1) (by omega)).symm)
      rw [he] at hprefix
      exact ⟨ρ', w', hprefix.trans hnext, hmatch'⟩
  exact aux n (Nat.le_refl _)

/-- Compose native body execution with the checked return in the same block. -/
theorem NativeCheckedBody.block_return {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {f : Clif.Function} (body : NativeCheckedBody f)
    (bi start n entry : Nat) (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi)
    (hentry : 0 < n → (r 0).offset = entry)
    {b : Clif.Block} {xs : List Nat} {vb : VBlock} {vals : List Clif.Val}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .ret xs) (hv : body.vcode.blocks[bi]? = some vb)
    (hexit : (if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size) =
      vb.insts.size - 1)
    (hc : nativeReturnB f body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    (hvals : (s n).frame.getMany (xs ++ sretRet f) = .ok vals) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    let sem := nativeQSem F Rd fn base
    let matching := fun (st : Clif.State) (ρ : Nat → CV) (w : Arm.ArmState) =>
      ValsHeld st.frame (ρ ∘ gn) ∧ MR st.frame.slots st.mem w
    (∀ j < n, ∀ ρ w, matching (s j) ρ w →
      ∃ ρ' w', Star (VStep body.vcode sem) (.run ⟨bi, (r j).offset, ρ, w⟩)
        (.run ⟨bi, (r j).offset + (r j).after.emitted.size, ρ', w'⟩) ∧
        matching (s (j + 1)) ρ' w') →
    ∀ ρ w, matching (s 0) ρ w →
      ∃ outs w', Star (VStep body.vcode sem) (.run ⟨bi, entry, ρ, w⟩) (.ret outs w') ∧
        MR (s n).frame.slots (s n).mem w' ∧ outs.length = vals.length ∧
        ∀ (j : Nat) v, vals[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  intro gn sem matching step ρ w hm
  obtain ⟨ρ', w', hprefix, hheld, hmem⟩ :=
    body.stmt_sequence (sem := sem) bi start n entry s r hr hblock hentry matching step ρ w hm
  rw [hexit] at hprefix
  obtain ⟨outs, hstep, hlen, hres⟩ :=
    nativeReturn_source_values hret body hb ht hv hc ρ' w' hvals VHolds hheld
  exact ⟨outs, w', hprefix.trans (Star.single hstep), hmem, hlen, hres⟩

/-- Establish the body invariant after checked ABI entry, using the same
final resolver as the statement and return simulations. -/
theorem NativeCheckedBody.entry_to_body {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {f : Clif.Function} (body : NativeCheckedBody f)
    {syms : String → Option Nat} (hM : MemRefines F fn.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F fn.slotBase base)
    (hMR : MRStable F MR) (hd : Driver.DriverSem base)
    {dests : List Nat} {locs : List ArgLoc} {area : Nat} {pins : List (Reg × Reg)}
    {args : List Clif.Val} {s : Clif.State} {ρ : Nat → CV} {w : Arm.ArmState}
    (hregs : Clif.Regs.empty.setMany dests args = some s.frame.regs)
    (hargs : NativeQArgsAtEntry F f.sig args w)
    (hread : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hcheck : nativeEntryStaticB f body.ctx
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) body.vcode
      locs area dests pins = true)
    (hfixed : dests.all (fun d =>
      nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d) = true)
    (hm : MR s.frame.slots s.mem w) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨0, 0, ρ, w⟩)
        (.run ⟨0, 1 + (nativeStackSchedule dests locs args).length, ρ', w'⟩) ∧
      ValsHeld s.frame (ρ' ∘ gn) ∧ MR s.frame.slots s.mem w' := by
  obtain ⟨ρ', w', hheld, hw, hstep⟩ := nativeQEntry_held_steps hM hFP hregs hargs hread hd hcheck
  refine ⟨ρ', w', hstep, ?_, hMR _ _ _ _ hw.nf hm⟩
  intro d v hv
  have hmem : d ∈ dests := by
    by_cases hn : d ∈ dests
    · exact hn
    · have he := Driver.setMany_other hregs hn
      rw [hv] at he
      cases he
  have hgn := beq_iff_eq.mp (List.all_eq_true.mp hfixed d hmem)
  change VHolds v (ρ' (nativeResolvedNum body.state.alias (body.state.alias.size + 1) d))
  rw [hgn]
  exact hheld d v hv

/-- Prefix a complete checked body run with actual native argument setup. -/
theorem NativeCheckedBody.entry_return {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {f : Clif.Function} (body : NativeCheckedBody f)
    {syms : String → Option Nat} (hM : MemRefines F fn.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F fn.slotBase base)
    (hMR : MRStable F MR) (hd : Driver.DriverSem base)
    {dests : List Nat} {locs : List ArgLoc} {area : Nat} {pins : List (Reg × Reg)}
    {args : List Clif.Val} {s t : Clif.State} {ρ : Nat → CV} {w : Arm.ArmState}
    (hregs : Clif.Regs.empty.setMany dests args = some s.frame.regs)
    (hargs : NativeQArgsAtEntry F f.sig args w)
    (hread : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hcheck : nativeEntryStaticB f body.ctx
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) body.vcode
      locs area dests pins = true)
    (hfixed : dests.all (fun d =>
      nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d) = true)
    (hm : MR s.frame.slots s.mem w) {vals : List Clif.Val} :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    let sem := nativeQSem F Rd fn base
    (∀ file world, ValsHeld s.frame (file ∘ gn) → MR s.frame.slots s.mem world →
      ∃ outs w', Star (VStep body.vcode sem)
          (.run ⟨0, 1 + (nativeStackSchedule dests locs args).length, file, world⟩) (.ret outs w') ∧
        MR t.frame.slots t.mem w' ∧ outs.length = vals.length ∧
        ∀ (j : Nat) v, vals[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a) →
    ∃ outs w', Star (VStep body.vcode sem) (.run ⟨0, 0, ρ, w⟩) (.ret outs w') ∧
      MR t.frame.slots t.mem w' ∧ outs.length = vals.length ∧
      ∀ (j : Nat) v, vals[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  intro gn sem run
  obtain ⟨ρ₁, w₁, hp, hv₁, hm₁⟩ :=
    body.entry_to_body hM hFP hMR hd hregs hargs hread hcheck hfixed hm
  obtain ⟨outs, w', hs, hm', hlen, hres⟩ := run ρ₁ w₁ hv₁ hm₁
  exact ⟨outs, w', hp.trans hs, hm', hlen, hres⟩

/-- Recheck a memory receipt with the pinned selector. No other statement
needs this check, because its code is validated directly. -/
def nativeMemoryReplayB (ctx : Ctx) (r : LowerStmtReceipt) : Bool :=
  match runTerm ctx "lower" [.inst r.inst] r.before with
  | .ok (some (.regsVec rs), st, tr) =>
    decide (rs = r.results) && decide (tr = r.trace) &&
      decide (st.nextVreg = r.after.nextVreg) && decide (st.classes = r.after.classes) &&
      decide (st.emitted = r.after.emitted) && decide (st.outgoing = r.after.outgoing)
  | _ => false

theorem nativeMemoryReplayB_sound {ctx : Ctx} {r : LowerStmtReceipt}
    (h : nativeMemoryReplayB ctx r = true) :
    runTerm ctx "lower" [.inst r.inst] r.before = .ok (some (.regsVec r.results), r.after, r.trace) := by
  unfold nativeMemoryReplayB at h
  split at h
  · rename_i rs st tr hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hrs, htr⟩, hn⟩, hc⟩, he⟩, ho⟩ := h
    have stateEq (a b : LState) (hn : a.nextVreg = b.nextVreg) (hc : a.classes = b.classes)
        (he : a.emitted = b.emitted) (ho : a.outgoing = b.outgoing) : a = b := by
      cases a
      cases b
      cases hn
      cases hc
      cases he
      cases ho
      rfl
    exact hr.trans (congrArg Except.ok (Prod.ext (congrArg (some ∘ V.regsVec) hrs)
      (Prod.ext (stateEq st r.after hn hc he ho) htr)))
  · cases h

private def nativeBitcastReceiptB (inst : Clif.Inst) (r : LowerStmtReceipt) : Bool :=
  match inst with
  | .bitcast (.vec _) fl x => nativeBitcastB fl x r.before r.after (.regsVec r.results)
  | _ => false

private theorem nativeBitcastReceiptB_sound {inst : Clif.Inst} {r : LowerStmtReceipt}
    (h : nativeBitcastReceiptB inst r = true) :
    ∃ sh fl x, inst = .bitcast (.vec sh) fl x ∧
      nativeBitcastB fl x r.before r.after (.regsVec r.results) = true := by
  unfold nativeBitcastReceiptB at h
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

/-- Check the source-independent hypotheses of native statement simulation
against the captured state and indexed CLIF instruction. -/
def nativeStatementReadyB {f : Clif.Function} (body : NativeCheckedBody f)
    (stmt : Clif.Stmt) (r : LowerStmtReceipt) : Bool :=
  decide (body.ctx.valReg.size ≤ r.before.nextVreg) &&
    decide (body.state.alias.size ≤ r.before.nextVreg) &&
    decide (r.before.emitted = #[]) && nativeNonCallB stmt.inst && decide stmt.results.Nodup &&
    (if qMemTraceB body.ctx stmt.inst r.trace then nativeMemoryReplayB body.ctx r
      else nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results) ||
        nativeBitcastReceiptB stmt.inst r)

theorem nativeStatementReadyB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (h : nativeStatementReadyB body stmt r = true) :
    ValsBelow body.ctx r.before ∧ body.state.alias.size ≤ r.before.nextVreg ∧
      r.before.emitted = #[] ∧ nativeNonCallB stmt.inst = true ∧ stmt.results.Nodup ∧
      (qMemTraceB body.ctx stmt.inst r.trace = true ∨
        nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results) = true ∨
        ∃ sh fl x, stmt.inst = .bitcast (.vec sh) fl x ∧
          nativeBitcastB fl x r.before r.after (.regsVec r.results) = true) ∧
      (qMemTraceB body.ctx stmt.inst r.trace = true →
        runTerm body.ctx "lower" [.inst r.inst] r.before = .ok (some (.regsVec r.results), r.after, r.trace)) := by
  simp only [nativeStatementReadyB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hv, ht⟩, he⟩, hp⟩, hn⟩, hs⟩ := h
  refine ⟨?_, ht, he, hp, hn, ?_⟩
  · intro x reg hx
    by_cases hl : x < body.ctx.valReg.size
    · omega
    · simp [Ctx.valueReg?, Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at hx
  · by_cases hm : qMemTraceB body.ctx stmt.inst r.trace = true
    · simp only [hm, ite_true] at hs
      exact ⟨.inl hm, fun _ => nativeMemoryReplayB_sound hs⟩
    · simp only [hm, ite_false] at hs
      refine ⟨.inr ?_, fun h => (hm h).elim⟩
      by_cases hselect : nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results) = true
      · exact .inl hselect
      · have hf : nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results) = false := by
          cases he : nativeSelectRunB body.ctx r.inst r.before r.after (.regsVec r.results)
          · rfl
          · exact (hselect he).elim
        simp only [hf, Bool.false_or] at hs
        exact .inr (nativeBitcastReceiptB_sound hs)

/-- Check the semantic readiness of every recorded body statement. No
statement can opt out of the check by omitting its indexed source record. -/
def nativeBodyReadyB {f : Clif.Function} (body : NativeCheckedBody f) : Bool :=
  body.state.receipts.all fun r =>
    match body.ctx.insts[r.inst]? with
    | some info =>
      match info.clif with
      | some inst => nativeStatementReadyB body ⟨info.results, inst⟩ r
      | none => false
    | none => false

theorem nativeBodyReadyB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    (h : nativeBodyReadyB body = true) {i bi : Nat} {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt))
    (hr : body.state.receipts[i]? = some r) :
    nativeStatementReadyB body stmt r = true := by
  obtain ⟨r', info, _, hr', _, hi, hc, hres, _, _, _⟩ := body.statement hs
  rw [hr] at hr'
  cases hr'
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hr
  have hcheck := Array.all_eq_true.mp h i hlt
  rw [hget] at hcheck
  cases stmt
  simpa only [hi, hc, hres] using hcheck

/-- Every defined source register resolves below the next fresh temporary.
Unlike a list of live registers, this invariant only needs one bound. -/
def NativeRegsBelow (gn : Nat → Nat) (lo : Nat) (regs : Clif.Regs) : Prop :=
  ∀ x v, regs x = some v → gn x < lo

theorem NativeRegsBelow.setMany {gn : Nat → Nat} {lo hi : Nat} {regs regs' : Clif.Regs}
    {dests : List Nat} {vals : List Clif.Val} (h : NativeRegsBelow gn lo regs) (hle : lo ≤ hi)
    (hset : regs.setMany dests vals = some regs')
    (hd : dests.all (fun x => decide (gn x < hi)) = true) :
    NativeRegsBelow gn hi regs' := by
  intro x v hx
  by_cases hm : x ∈ dests
  · exact of_decide_eq_true (List.all_eq_true.mp hd x hm)
  · have he := Driver.setMany_other hset hm
    rw [hx] at he
    exact Nat.lt_of_lt_of_le (h x v he.symm) hle

theorem NativeRegsBelow.noClobber {gn : Nat → Nat} {lo hi : Nat} {regs : Clif.Regs}
    (h : NativeRegsBelow gn lo regs) (x : Nat) (hx : (regs x).isSome) :
    ¬ (lo ≤ gn x ∧ gn x < hi) := by
  cases he : regs x with
  | none => simp [he] at hx
  | some v =>
    have hv := h x v he
    omega

/-- Check that the ABI-defined entry values cannot overlap the first
statement's temporary range. If there are no receipts, no bound is needed. -/
def nativeEntryBoundB {f : Clif.Function} (body : NativeCheckedBody f) (dests : List Nat) : Bool :=
  (body.state.receipts[0]?).all fun r => dests.all fun x => decide
    (nativeResolvedNum body.state.alias (body.state.alias.size + 1) x < r.before.nextVreg)

theorem nativeEntryBoundB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    {dests : List Nat} {args : List Clif.Val} {regs : Clif.Regs} {r : LowerStmtReceipt}
    (h : nativeEntryBoundB body dests = true)
    (hr : body.state.receipts[0]? = some r)
    (hregs : Clif.Regs.empty.setMany dests args = some regs) :
    NativeRegsBelow (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      r.before.nextVreg regs := by
  have hbelow : NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1)) 0 Clif.Regs.empty := by
    intro x v hx
    cases hx
  exact hbelow.setMany (Nat.zero_le _) hregs (by simpa [nativeEntryBoundB, hr] using h)

/-- Source function entry defines only the checked ABI arguments. -/
theorem nativeEntryBoundB_enterFunc {f : Clif.Function} {body : NativeCheckedBody f}
    {b : Clif.Block} {args : List Clif.Val} {fr : Clif.Frame} {cm cm' : Clif.Mem}
    {r : LowerStmtReceipt}
    (hb : f.entry? = some b) (he : Clif.enterFunc f args cm = .ok (fr, cm'))
    (h : nativeEntryBoundB body (b.params.map Prod.fst) = true)
    (hr : body.state.receipts[0]? = some r) :
    NativeRegsBelow (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      r.before.nextVreg fr.regs := by
  obtain ⟨target, regs, ht, _, _, hregs, _, hfr⟩ := Opt.enterFunc_ok he
  rw [hb] at ht
  cases ht
  rw [hfr]
  exact nativeEntryBoundB_sound h hr hregs

/-- Check the lowered context for the values defined at source function
entry. An entry parameter must not be attributed to an instruction. -/
def nativeEntryDFGB (ctx : Ctx) (b : Clif.Block) : Bool :=
  b.params.all fun (x, ty) =>
    decide (ctx.valueType? x = some (CTy.ofClif ty)) && (ctx.defInst? x).isNone

theorem nativeEntryDFGB_param {ctx : Ctx} {b : Clif.Block} {q : Nat × Clif.Ty}
    (h : nativeEntryDFGB ctx b = true) (hq : q ∈ b.params) :
    ctx.valueType? q.1 = some (CTy.ofClif q.2) ∧ ctx.defInst? q.1 = none := by
  have hc := List.all_eq_true.mp h q hq
  change (decide (ctx.valueType? q.1 = some (CTy.ofClif q.2)) &&
    (ctx.defInst? q.1).isNone) = true at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1, by cases hd : ctx.defInst? q.1 <;> simp_all⟩

theorem nativeEntryDFGB_sound {f : Clif.Function} {ctx : Ctx} {b : Clif.Block}
    {args : List Clif.Val} {fr : Clif.Frame} {cm cm' : Clif.Mem}
    (hb : f.entry? = some b) (he : Clif.enterFunc f args cm = .ok (fr, cm'))
    (hnd : (b.params.map Prod.fst).Nodup) (h : nativeEntryDFGB ctx b = true) :
    DFGCons ctx fr := by
  obtain ⟨entry, regs, hentry, _, htypes, hset, _, hfr⟩ := Opt.enterFunc_ok he
  rw [hb] at hentry
  cases hentry
  have hparam : ∀ x v, fr.regs x = some v → x ∈ b.params.map Prod.fst := by
    intro x v hx
    by_cases hn : x ∈ b.params.map Prod.fst
    · exact hn
    · have hr := Driver.setMany_other hset hn
      rw [hfr] at hx
      change regs x = some v at hx
      rw [hx] at hr
      cases hr
  refine ⟨?_, ?_⟩
  · intro x j info cl v hdef _ _ _ hx
    obtain ⟨q, hq, hqx⟩ := List.mem_map.mp (hparam x v hx)
    have hc := (nativeEntryDFGB_param h hq).2
    rw [hqx, hdef] at hc
    cases hc
  · intro x ty v hty hx
    have hm := hparam x v hx
    rw [hfr] at hx
    obtain ⟨q, hq, hqx, hv⟩ := Driver.setMany_param_ty hset hnd htypes hm hx
    have hc := (nativeEntryDFGB_param h hq).1
    rw [hqx, hty] at hc
    exact (congrArg CTy.ofClif hv).trans (Option.some.inj hc).symm

/-- Original CLIF step and its receipt position, independent of register projection. -/
structure NativeTraceStep {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (env : Clif.Env) (p : Clif.Program)
    (i bi : Nat) (r : LowerStmtReceipt) (s t : Clif.State) : Prop where
  source : ∃ stmt rest, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) ∧
    s.frame.body = stmt :: rest
  step : Clif.step env p s = .next t
  func : s.frame.func = body.ctx.func
  readable : InitIn Rd s.mem

/-- A trace step tracking all source registers also maintains full DFG consistency. -/
structure NativeSourceStep {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (env : Clif.Env) (p : Clif.Program)
    (i bi : Nat) (r : LowerStmtReceipt) (s t : Clif.State) : Prop
    extends NativeTraceStep body Rd env p i bi r s t where
  dfg : DFGCons body.ctx s.frame

/-- A checked non-call statement changes only the register file, remaining
body, and memory. This exposes the source transition without re-running it. -/
theorem NativeTraceStep.transition_of_noncall {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State}
    (h : NativeTraceStep body Rd env p i bi r s t)
    (hnoncall : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      nativeNonCallB stmt.inst = true) :
    ∃ stmt rest vals regs mem, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) ∧
      s.frame.body = stmt :: rest ∧ s.frame.regs.setMany stmt.results vals = some regs ∧
      t = { s with frame := { s.frame with regs, body := rest }, mem } ∧
      t.mem.allocs = s.mem.allocs ∧ Clif.evalInst s.frame s.mem stmt.inst = .ok (vals, mem) := by
  obtain ⟨stmt, rest, hs, hb⟩ := h.source
  have hnc := hnoncall stmt hs
  have hcall : ∀ fn args, stmt.inst ≠ .call fn args := by
    intro fn args he
    simp [he, nativeNonCallB] at hnc
  have hind : ∀ sig callee args, stmt.inst ≠ .callIndirect sig callee args := by
    intro sig callee args he
    simp [he, nativeNonCallB] at hnc
  have hstep := h.step
  rw [Clif.step_inst env p s stmt rest hb hcall hind] at hstep
  cases he : Clif.evalInst s.frame s.mem stmt.inst with
  | trap _ => simp [he] at hstep
  | stuck _ => simp [he] at hstep
  | ok pair =>
    obtain ⟨vals, cm⟩ := pair
    simp only [he, Clif.StepResult.ofRes_ok, Clif.continueWith] at hstep
    split at hstep
    · rename_i regs hset
      cases hstep
      exact ⟨stmt, rest, vals, regs, cm, hs, hb, hset, rfl, evalInst_allocs he, he⟩
    · cases hstep

theorem NativeTraceStep.transition {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State}
    (h : NativeTraceStep body Rd env p i bi r s t) (hready : nativeBodyReadyB body = true)
    (hr : body.state.receipts[i]? = some r) :
    ∃ stmt rest vals regs mem, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) ∧
      s.frame.body = stmt :: rest ∧ s.frame.regs.setMany stmt.results vals = some regs ∧
      t = { s with frame := { s.frame with regs, body := rest }, mem } ∧
      t.mem.allocs = s.mem.allocs ∧ Clif.evalInst s.frame s.mem stmt.inst = .ok (vals, mem) :=
  h.transition_of_noncall fun _ hs =>
    (nativeStatementReadyB_sound (nativeBodyReadyB_sound hready hs hr)).2.2.2.1

abbrev NativeSourceStep.transition {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State}
    (h : NativeSourceStep body Rd env p i bi r s t) :=
  h.toNativeTraceStep.transition

/-- Propagate the resolved-register bound across a successful CLIF statement.
Only the new result destinations need checking; old values keep their bound. -/
theorem NativeSourceStep.regsBelow {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State}
    (h : NativeSourceStep body Rd env p i bi r s t) (hready : nativeBodyReadyB body = true)
    (hr : body.state.receipts[i]? = some r)
    {lo hi : Nat} (hle : lo ≤ hi) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    NativeRegsBelow gn lo s.frame.regs →
    (∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      stmt.results.all (fun x => decide (gn x < hi)) = true) →
    NativeRegsBelow gn hi t.frame.regs := by
  intro gn hbelow hnew
  obtain ⟨stmt, _, _, _, _, hs, _, hset, rfl, _, _⟩ := h.transition hready hr
  exact hbelow.setMany hle hset (hnew stmt hs)

/-- A complete statement trace leaves the original terminator ready to run. -/
theorem nativeTrace_term {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {start n bi : Nat} {r : Nat → LowerStmtReceipt} {s : Nat → Clif.State}
    (hready : nativeBodyReadyB body = true)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (htrace : ∀ j < n, NativeSourceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hlen : (s 0).frame.body.length = n) :
    (s n).frame.body = [] ∧ (s n).frame.func = (s 0).frame.func ∧
      (s n).frame.term = (s 0).frame.term := by
  have aux : ∀ j ≤ n, (s j).frame.body.length + j = n ∧
      (s j).frame.func = (s 0).frame.func ∧ (s j).frame.term = (s 0).frame.term := by
    intro j
    induction j with
    | zero => simp [hlen]
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      obtain ⟨hl, hf, ht⟩ := ih (by omega)
      obtain ⟨_, rest, _, _, _, _, hbody, _, hs, _, _⟩ :=
        (htrace j hj').transition hready (hr j hj')
      rw [hbody] at hl
      change rest.length + 1 + j = n at hl
      exact ⟨by rw [hs]; change rest.length + (j + 1) = n; omega,
        by simpa [hs] using hf, by simpa [hs] using ht⟩
  obtain ⟨hl, hf, ht⟩ := aux n (Nat.le_refl n)
  exact ⟨List.length_eq_zero_iff.mp (by omega), hf, ht⟩

/-- Number of original source statements before block `bi`. Entry setup and
synthetic edges do not consume source receipt indices. -/
def nativeBlockStart (f : Clif.Function) (bi : Nat) : Nat :=
  ((f.blocks.take bi).map (·.body.length)).sum

private theorem nativeSourceAt_aux :
    ∀ (bs : List Clif.Block) (base bi j : Nat) (b : Clif.Block) (stmt : Clif.Stmt),
      bs[bi]? = some b → b.body[j]? = some stmt →
      ((bs.zipIdx base).flatMap fun (blk, i) => blk.body.map fun s => (i, s))[((bs.take bi).map (·.body.length)).sum + j]? =
        some (base + bi, stmt)
  | [], _, _, _, _, _, hb, _ => by simp at hb
  | head :: tail, base, 0, j, b, stmt, hb, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst head
    have hj := (List.getElem?_eq_some_iff.mp hs).1
    simp only [List.zipIdx_cons, List.flatMap_cons, List.take_zero, List.map_nil,
      List.sum_nil, Nat.zero_add, Nat.add_zero]
    rw [List.getElem?_append_left (by simpa using hj)]
    simp [List.getElem?_map, hs]
  | head :: tail, base, bi + 1, j, b, stmt, hb, hs => by
    simp only [List.getElem?_cons_succ] at hb
    simp only [List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons, List.map_cons,
      List.sum_cons, Nat.add_assoc]
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      nativeSourceAt_aux tail (base + 1) bi j b stmt hb hs

theorem nativeSourceAt {f : Clif.Function} {bi j : Nat} {b : Clif.Block} {stmt : Clif.Stmt}
    (hb : f.blocks[bi]? = some b) (hs : b.body[j]? = some stmt) :
    (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) := by
  simpa [Driver.nativeSourceStmts, nativeBlockStart] using
    nativeSourceAt_aux f.blocks 0 bi j b stmt hb hs

/-- Each source statement has a receipt in its canonical block slice. -/
theorem NativeCheckedBody.statement_at {f : Clif.Function} (body : NativeCheckedBody f)
    {bi j : Nat} {b : Clif.Block} (hb : f.blocks[bi]? = some b) (hj : j < b.body.length) :
    ∃ r, body.state.receipts[nativeBlockStart f bi + j]? = some r ∧ r.block = bi := by
  obtain ⟨r, _, _, hr, hblock, _⟩ := body.statement
    (nativeSourceAt hb (List.getElem?_eq_getElem hj))
  exact ⟨r, hr, hblock⟩

/-- Attach original interpreter steps to their indexed receipts, without
assuming that calls preserve the allocation footprint. -/
theorem NativeCheckedBody.trace_of_suffixes {f : Clif.Function} (body : NativeCheckedBody f)
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {bi : Nat} {b : Clif.Block} {s : Nat → Clif.State}
    (hb : f.blocks[bi]? = some b)
    (hsuffix : ∀ j < b.body.length, (s j).frame.body = b.body.drop j)
    (hstep : ∀ j < b.body.length, Clif.step env p (s j) = .next (s (j + 1)))
    (hfunc : ∀ j < b.body.length, (s j).frame.func = body.ctx.func)
    (hread : ∀ j < b.body.length, InitIn Rd (s j).mem) :
    ∃ r : Nat → LowerStmtReceipt,
      (∀ j < b.body.length, body.state.receipts[nativeBlockStart f bi + j]? = some (r j)) ∧
      (∀ j < b.body.length, (r j).block = bi) ∧
      (∀ j < b.body.length,
        NativeTraceStep body Rd env p (nativeBlockStart f bi + j) bi (r j) (s j) (s (j + 1))) := by
  classical
  let r := fun j => if hj : j < b.body.length then
    Classical.choose (body.statement_at hb hj) else ⟨0, 0, 0, body.state.st, body.state.st, [], []⟩
  have hreceipt : ∀ j < b.body.length,
      body.state.receipts[nativeBlockStart f bi + j]? = some (r j) ∧ (r j).block = bi := by
    intro j hj
    simpa only [r, dif_pos hj] using Classical.choose_spec (body.statement_at hb hj)
  refine ⟨r, fun j hj => (hreceipt j hj).1, fun j hj => (hreceipt j hj).2, ?_⟩
  intro j hj
  refine ⟨⟨b.body[j], b.body.drop (j + 1), nativeSourceAt hb (List.getElem?_eq_getElem hj), ?_⟩,
    hstep j hj, hfunc j hj, hread j hj⟩
  rw [hsuffix j hj, List.drop_eq_getElem_cons hj]

/-- A readable allocation footprint remains sufficient after stores
initialize previously uninitialized bytes. -/
theorem native_initIn_of_allocs {Rd : BitVec 64 → Prop} {cm cm' : Clif.Mem}
    (h : ∀ a, cm.valid a 1 = true → Rd (BitVec.ofNat 64 a))
    (ha : cm'.allocs = cm.allocs) : InitIn Rd cm' := by
  intro a hv _
  exact h a (by simpa only [Clif.Mem.valid, ha] using hv)

/-- Check that the result type inferred for each produced value agrees
with the type of its SSA name in the lowering context. -/
def nativeResultTypesB (ctx : Ctx) (r : LowerStmtReceipt) : Bool :=
  (ctx.insts[r.inst]?).any fun info =>
    (info.results.zip info.resTys).all fun (x, ty) => decide (ctx.valueType? x = some ty)

theorem NativeSourceStep.frameTyped {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State}
    (h : NativeSourceStep body Rd env p i bi r s t)
    (hready : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      nativeStatementReadyB body stmt r = true)
    (hr : body.state.receipts[i]? = some r) (hctx : nativeQCtxCheck f body.ctx = true)
    (hc : nativeResultTypesB body.ctx r = true) :
    FrameTyped body.ctx t.frame := by
  obtain ⟨stmt, _, vals, regs, _, hs, _, hset, hnext, _, heval⟩ :=
    h.toNativeTraceStep.transition_of_noncall fun s hs => (nativeStatementReadyB_sound (hready s hs)).2.2.2.1
  obtain ⟨r', info, _, hrow, _, hi, hinst, hresults, _, _, _⟩ := body.statement hs
  rw [hr] at hrow
  cases hrow
  obtain ⟨_, _, _, _, hnd, _, _⟩ :=
    nativeStatementReadyB_sound (hready stmt hs)
  obtain ⟨tys, htys, hmeta, _⟩ := (nativeQCtxCheck_sound hctx).resTys _ _ _ hi hinst
  have hty := Driver.evalInst_types heval htys
  simp only [nativeResultTypesB, hi, Option.any] at hc
  intro x ty v ht hv
  rw [hnext] at hv
  change regs x = some v at hv
  by_cases hx : x ∈ stmt.results
  · obtain ⟨j, value, hj, hm, hvalue⟩ := Driver.setMany_mem hset hnd x hx
    rw [hv] at hvalue
    cases hvalue
    have hmt : info.resTys[j]? = some (CTy.ofClif v.ty) := by
      rw [hmeta, ← hty]
      simp [List.getElem?_map, hm]
    have hjs : info.results[j]? = some x := by simpa only [hresults] using hj
    have hzip : (info.results.zip info.resTys)[j]? = some (x, CTy.ofClif v.ty) :=
      List.getElem?_zip_eq_some.mpr ⟨hjs, hmt⟩
    have hh := List.all_eq_true.mp hc _ (List.mem_of_getElem? hzip)
    change decide (body.ctx.valueType? x = some (CTy.ofClif v.ty)) = true at hh
    exact Option.some.inj ((of_decide_eq_true hh).symm.trans ht)
  · exact h.dfg.2 x ty v ht ((Driver.setMany_other hset hx).symm.trans hv)

/-- Validate a receipt's definition ownership and reject self-referential
result writes using the original instruction operands. -/
def nativeWriteOriginB (ctx : Ctx) (r : LowerStmtReceipt) : Bool :=
  (ctx.insts[r.inst]?).any fun info =>
    (info.clif).any fun inst =>
      info.results.all (fun x => decide (ctx.defInst? x = some r.inst)) &&
      (Driver.instArgs inst).all (fun x => !info.results.contains x)

theorem NativeCheckedBody.writeOrigin {f : Clif.Function} (body : NativeCheckedBody f)
    {i bi : Nat} {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt))
    (hr : body.state.receipts[i]? = some r)
    (h : nativeWriteOriginB body.ctx r = true) :
    (∀ x ∈ stmt.results, body.ctx.defInst? x = some r.inst) ∧
    (∀ y ∈ Driver.instArgs stmt.inst, y ∉ stmt.results) := by
  obtain ⟨row, info, _, hrow, _, hi, hinst, hres, _, _, _⟩ := body.statement hs
  rw [hr] at hrow
  cases hrow
  simpa [nativeWriteOriginB, hi, hinst, hres, List.contains_iff_mem] using h

/-- The write set may not invalidate an inherited pure definition. -/
def NativeDFGStep (ctx : Ctx) (r : LowerStmtReceipt) (fr : Clif.Frame) (stmt : Clif.Stmt) : Prop :=
  (∀ x ∈ stmt.results, ctx.defInst? x = some r.inst) ∧
  (∀ y ∈ Driver.instArgs stmt.inst, y ∉ stmt.results) ∧
  (∀ x d info cl v, x ∉ stmt.results → fr.regs x = some v →
    ctx.defInst? x = some d → ctx.insts[d]? = some info →
    info.clif = some cl → pureInst cl = true →
    ∀ y ∈ Driver.instArgs cl, y ∉ stmt.results)

/-- Preserve DFG consistency when the statement writes its own definitions
without overwriting operands of inherited pure definitions. -/
theorem NativeSourceStep.dfg_next {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State}
    (h : NativeSourceStep body Rd env p i bi r s t)
    (hready : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      nativeStatementReadyB body stmt r = true)
    (hr : body.state.receipts[i]? = some r) (hctx : nativeQCtxCheck f body.ctx = true)
    (hresult : nativeResultTypesB body.ctx r = true)
    (hssa : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      NativeDFGStep body.ctx r s.frame stmt) :
    DFGCons body.ctx t.frame := by
  refine ⟨?_, h.frameTyped hready hr hctx hresult⟩
  obtain ⟨stmt, rest, vals, regs, _, hs, _, hset, hnext, _, heval⟩ :=
    h.toNativeTraceStep.transition_of_noncall fun s hs => (nativeStatementReadyB_sound (hready s hs)).2.2.2.1
  obtain ⟨howner, hself, hstable⟩ := hssa stmt hs
  obtain ⟨r', info, _, hrow, _, hi, hinst, hresults, _, _, _⟩ := body.statement hs
  rw [hr] at hrow
  cases hrow
  obtain ⟨_, _, _, _, hnd, _, _⟩ :=
    nativeStatementReadyB_sound (hready stmt hs)
  intro x d old cl v hd hdi hcl hp hv
  rw [hnext] at hv ⊢
  change regs x = some v at hv
  by_cases hx : x ∈ stmt.results
  · have hd' := howner x hx
    rw [hd] at hd'
    cases hd'
    rw [hi] at hdi
    cases hdi
    rw [hinst] at hcl
    cases hcl
    obtain ⟨_, hall⟩ := Driver.evalInst_pure hp heval
    obtain ⟨j, v', hj, hv', hvx⟩ := Driver.setMany_mem hset hnd x hx
    rw [hv] at hvx
    cases hvx
    refine ⟨vals, fun cm => ?_, ?_⟩
    · rw [← hall cm]
      refine Driver.evalInst_congr (fr := s.frame) (fr' := { s.frame with regs, body := rest })
        rfl rfl cm _ (fun y hy => Driver.setMany_other hset (hself y hy))
    · rw [hresults]
      exact Driver.lookup_zip_nodup hnd (Driver.setMany_length hset) j x _ hj hv'
  · have hxv := (Driver.setMany_other hset hx).symm.trans hv
    obtain ⟨values, he, hv'⟩ := h.dfg.1 x d old cl v hd hdi hcl hp hxv
    refine ⟨values, fun cm => ?_, hv'⟩
    rw [← he cm]
    exact Driver.evalInst_congr (fr := s.frame) (fr' := { s.frame with regs, body := rest })
      rfl rfl cm _ (fun y hy =>
        Driver.setMany_other hset (hstable x d old cl v hx hxv hd hdi hcl hp y hy))

def nativeBodyDefsB {f : Clif.Function} (body : NativeCheckedBody f) : Bool :=
  body.state.receipts.all fun r => nativeResultTypesB body.ctx r && nativeWriteOriginB body.ctx r

theorem nativeBodyDefsB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    (h : nativeBodyDefsB body = true) {i : Nat} {r : LowerStmtReceipt}
    (hr : body.state.receipts[i]? = some r) :
    nativeResultTypesB body.ctx r = true ∧ nativeWriteOriginB body.ctx r = true := by
  have hc := Array.all_eq_true_iff_forall_mem.mp h r (Array.mem_of_getElem? hr)
  simpa only [Bool.and_eq_true] using hc

/-- A returning direct call preserves typed DFG facts: its new definitions
are not pure, and inherited pure definitions retain their operands. -/
theorem NativeCheckedBody.direct_call_dfg_after {f : Clif.Function}
    (body : NativeCheckedBody f)
    {i bi : Nat} {r : LowerStmtReceipt} {fn : Clif.FnRef} {args results : List Clif.ValueId}
    {fr : Clif.Frame} {regs : Clif.Regs} {outputs : List Clif.Val} {ext : Clif.ExtFunc}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, { results, inst := .call fn args }))
    (hr : body.state.receipts[i]? = some r)
    (hctx : nativeQCtxCheck f body.ctx = true) (hdefs : nativeBodyDefsB body = true)
    (hf : fr.func = body.ctx.func) (href : fr.func.extern? fn = some ext)
    (hty : outputs.map (·.ty) = Clif.AbiParam.tys ext.sig.returns)
    (hd : DFGCons body.ctx fr) (hset : fr.regs.setMany results outputs = some regs)
    (hnd : results.Nodup)
    (hstable : ∀ x d info cl v, x ∉ results → fr.regs x = some v →
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info →
      info.clif = some cl → pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∉ results) :
    DFGCons body.ctx { fr with regs } := by
  obtain ⟨r', info, _, hrow, _, hi, hcall, hresults, _, _, _⟩ := body.statement hs
  rw [hr] at hrow
  cases hrow
  obtain ⟨hc, hw⟩ := nativeBodyDefsB_sound hdefs hr
  have howner := (body.writeOrigin hs hr hw).1
  have hctx' := nativeQCtxCheck_sound hctx
  have href' : f.extern? fn = some ext := by
    simpa only [hf, hctx'.func] using href
  obtain ⟨tys, htys, hmeta, _⟩ := hctx'.resTys _ _ _ hi hcall
  have htypes : outputs.map (·.ty) = tys := by
    rw [hty]
    simpa [Clif.Inst.resultTypes, href', Clif.AbiParam.tys] using htys
  simp only [nativeResultTypesB, hi, Option.any] at hc
  refine ⟨?_, ?_⟩
  · intro x d old cl v hxdef hi' hcl hp hv
    change regs x = some v at hv
    by_cases hx : x ∈ results
    · have he := howner x hx
      rw [hxdef] at he
      cases he
      rw [hi] at hi'
      cases hi'
      rw [hcall] at hcl
      cases hcl
      simp [pureInst] at hp
    · have hv' := (Driver.setMany_other hset hx).symm.trans hv
      obtain ⟨vs, he, hval⟩ := hd.1 x d old cl v hxdef hi' hcl hp hv'
      refine ⟨vs, fun cm => ?_, hval⟩
      rw [← he cm]
      exact Driver.evalInst_congr (fr := fr) (fr' := {fr with regs}) rfl rfl cm _
        (fun y hy => Driver.setMany_other hset (hstable x d old cl v hx hv' hxdef hi' hcl hp y hy))
  · intro x ty v ht hv
    change regs x = some v at hv
    by_cases hx : x ∈ results
    · obtain ⟨j, value, hj, hm, hv'⟩ := Driver.setMany_mem hset hnd x hx
      rw [hv] at hv'
      cases hv'
      have hm' : info.resTys[j]? = some (CTy.ofClif v.ty) := by
        rw [hmeta, ← htypes]
        simp [List.getElem?_map, hm]
      have hzip : (info.results.zip info.resTys)[j]? = some (x, CTy.ofClif v.ty) :=
        List.getElem?_zip_eq_some.mpr ⟨by simpa only [hresults] using hj, hm'⟩
      have hh := List.all_eq_true.mp hc _ (List.mem_of_getElem? hzip)
      change decide (body.ctx.valueType? x = some (CTy.ofClif v.ty)) = true at hh
      exact Option.some.inj ((of_decide_eq_true hh).symm.trans ht)
    · exact hd.2 x ty v ht ((Driver.setMany_other hset hx).symm.trans hv)

def NativeBlockDFG {f : Clif.Function} (body : NativeCheckedBody f) (bi n : Nat)
    (s : Nat → Clif.State) : Prop :=
  ∀ j < n, ∀ stmt, (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) →
    ∀ x d info cl v, x ∉ stmt.results → (s j).frame.regs x = some v →
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info →
      info.clif = some cl → pureInst cl = true →
      ∀ y ∈ Driver.instArgs cl, y ∉ stmt.results

/-- Dropping unavailable registers preserves DFG consistency when the
available set is closed under pure-definition operands. -/
theorem nativeDFG_restrict {ctx : Ctx} {fr : Clif.Frame} {A : List Clif.ValueId}
    (hd : DFGCons ctx fr)
    (closed : ∀ x ∈ A, ∀ d info cl, ctx.defInst? x = some d → ctx.insts[d]? = some info →
      info.clif = some cl → pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A) :
    DFGCons ctx (Driver.restrict fr A) := by
  refine ⟨?_, ?_⟩
  · intro x d info cl v hdef hi hc hp hv
    have hx : x ∈ A := Driver.restrict_regs_isSome (fr := fr) (by rw [hv]; rfl)
    rw [Driver.restrict_regs_of_mem hx] at hv
    obtain ⟨vals, he, hv⟩ := hd.1 x d info cl v hdef hi hc hp hv
    refine ⟨vals, fun cm => ?_, hv⟩
    exact (Driver.evalInst_congr (fr := fr) (fr' := Driver.restrict fr A)
      rfl rfl cm cl (fun y hy => Driver.restrict_regs_of_mem (closed x hx d info cl hdef hi hc hp y hy))).trans
      (he cm)
  · intro x ty v ht hv
    have hx : x ∈ A := Driver.restrict_regs_isSome (fr := fr) (by rw [hv]; rfl)
    rw [Driver.restrict_regs_of_mem hx] at hv
    exact hd.2 x ty v ht hv

/-- Closure plus result freshness discharges the inherited-write obligation
on frames restricted to CFG-available values. -/
theorem nativeBlockDFG_restrict {f : Clif.Function} {body : NativeCheckedBody f} {bi n : Nat}
    {s : Nat → Clif.State} {A : Nat → List Clif.ValueId}
    (closed : ∀ j < n, ∀ x ∈ A j, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info →
      info.clif = some cl → pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A j)
    (fresh : ∀ j < n, ∀ stmt,
      (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) →
      ∀ y ∈ stmt.results, y ∉ A j) :
    NativeBlockDFG body bi n (fun j => { s j with frame := Driver.restrict (s j).frame (A j) }) := by
  intro j hj stmt hs x d info cl v _ hv hd hi hc hp y hy hw
  change (Driver.restrict (s j).frame (A j)).regs x = some v at hv
  have hx : x ∈ A j := Driver.restrict_regs_isSome (fr := (s j).frame) (by rw [hv]; rfl)
  exact fresh j hj stmt hs y hw (closed j hj x hx d info cl hd hi hc hp y hy)

/-- Corresponding register updates agree on newly available values, provided
every such value was already available or is written by the update. -/
theorem nativeSetMany_restrict {fr : Clif.Frame} {A B xs : List Clif.ValueId}
    {vs : List Clif.Val} {full tracked : Clif.Regs}
    (hf : fr.regs.setMany xs vs = some full)
    (ht : (Driver.restrict fr A).regs.setMany xs vs = some tracked)
    (hnd : xs.Nodup) (hkeep : ∀ x ∈ B, x ∈ A ∨ x ∈ xs) :
    (Driver.restrict { fr with regs := tracked } B).regs =
      (Driver.restrict { fr with regs := full } B).regs := by
  funext x
  by_cases hx : x ∈ B
  · simp only [Driver.restrict, hx, if_true]
    by_cases hw : x ∈ xs
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
      obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hj
      have hlt : j < vs.length := Driver.setMany_length hf ▸ hl
      have hv : vs[j]? = some vs[j] := List.getElem?_eq_getElem hlt
      exact (Driver.setMany_nodup ht hnd j x _ hj hv).trans
        (Driver.setMany_nodup hf hnd j x _ hj hv).symm
    · rw [Driver.setMany_other ht hw, Driver.setMany_other hf hw]
      exact Driver.restrict_regs_of_mem ((hkeep x hx).resolve_right hw)
  · simp [Driver.restrict, hx]

theorem nativeSetMany_exists (r : Clif.Regs) {xs : List Clif.ValueId}
    {vs : List Clif.Val} (h : xs.length = vs.length) :
    ∃ tracked, r.setMany xs vs = some tracked := by
  induction xs generalizing vs r with
  | nil =>
    cases vs with
    | nil => exact ⟨r, rfl⟩
    | cons => simp at h
  | cons x xs ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      have hlen : xs.length = vs.length := by simpa using h
      simpa only [Clif.Regs.setMany_cons] using ih (r.set x v) hlen

/-- The original instruction's outcome is replayable with only its available
operands, and publishing the results gives the same next projected file. -/
theorem nativeEval_project {fr : Clif.Frame} {cm cm' : Clif.Mem} {stmt : Clif.Stmt}
    {A B : List Clif.ValueId} {vals : List Clif.Val} {full : Clif.Regs}
    (he : Clif.evalInst fr cm stmt.inst = .ok (vals, cm'))
    (hf : fr.regs.setMany stmt.results vals = some full)
    (hargs : ∀ x ∈ Driver.instArgs stmt.inst, x ∈ A)
    (hnd : stmt.results.Nodup) (hkeep : ∀ x ∈ B, x ∈ A ∨ x ∈ stmt.results) :
    Clif.evalInst (Driver.restrict fr A) cm stmt.inst = .ok (vals, cm') ∧
    ∃ tracked, (Driver.restrict fr A).regs.setMany stmt.results vals = some tracked ∧
      (Driver.restrict { fr with regs := tracked } B).regs =
        (Driver.restrict { fr with regs := full } B).regs := by
  refine ⟨?_, ?_⟩
  · exact (Driver.evalInst_congr (fr := fr) (fr' := Driver.restrict fr A) rfl rfl cm stmt.inst
      (fun x hx => Driver.restrict_regs_of_mem (hargs x hx))).trans he
  · obtain ⟨tracked, ht⟩ := nativeSetMany_exists (Driver.restrict fr A).regs (Driver.setMany_length hf)
    exact ⟨tracked, ht, nativeSetMany_restrict hf ht hnd hkeep⟩

/-- Projected DFG consistency is inductive across original statements when
availability sets are closed, operands are live, and results are fresh. -/
theorem NativeTraceStep.projectDFG {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State} {A B : List Clif.ValueId}
    (h : NativeTraceStep body Rd env p i bi r s t)
    (hready : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      nativeStatementReadyB body stmt r = true)
    (hctx : nativeQCtxCheck f body.ctx = true)
    (hdefs : nativeBodyDefsB body = true) (hr : body.state.receipts[i]? = some r)
    (hd : DFGCons body.ctx (Driver.restrict s.frame A))
    (hclosed : ∀ S ∈ [A, B], ∀ x ∈ S, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ S)
    (hflow : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A) ∧ (∀ x ∈ B, x ∈ A ∨ x ∈ stmt.results) ∧
      (∀ x ∈ stmt.results, x ∉ A)) :
    DFGCons body.ctx (Driver.restrict t.frame B) := by
  obtain ⟨stmt, rest, vals, full, cm, hs, hb, hset, ht, _, he⟩ :=
    h.transition_of_noncall fun s hs => (nativeStatementReadyB_sound (hready s hs)).2.2.2.1
  obtain ⟨_, _, _, hnc, hnd, _, _⟩ := nativeStatementReadyB_sound (hready stmt hs)
  obtain ⟨hargs, hkeep, hfresh⟩ := hflow stmt hs
  obtain ⟨hp, tracked, hset', heq⟩ := nativeEval_project he hset hargs hnd hkeep
  let u : Clif.State := { s with frame := Driver.restrict s.frame A }
  let v : Clif.State := { s with frame := { s.frame with regs := tracked, body := rest }, mem := cm }
  have hstep : Clif.step env p u = .next v := by
    rw [Clif.step_inst env p u stmt rest hb
      (fun fn args he => by simp [he, nativeNonCallB] at hnc)
      (fun sig callee args he => by simp [he, nativeNonCallB] at hnc)]
    simp only [show Clif.evalInst u.frame u.mem stmt.inst = .ok (vals, cm) from hp,
      Clif.StepResult.ofRes_ok, Clif.continueWith, show u.frame.regs.setMany stmt.results vals = _ from hset']
    rfl
  have hu : NativeSourceStep body Rd env p i bi r u v :=
    ⟨⟨⟨stmt, rest, hs, hb⟩, hstep, h.func, h.readable⟩, hd⟩
  obtain ⟨hty, hw⟩ := nativeBodyDefsB_sound hdefs hr
  have hstable : ∀ stm, (Driver.nativeSourceStmts f)[i]? = some (bi, stm) →
      NativeDFGStep body.ctx r u.frame stm := by
    intro stm hstm
    have he' : stmt = stm := congrArg Prod.snd (Option.some.inj (hs.symm.trans hstm))
    subst stm
    refine ⟨(body.writeOrigin hs hr hw).1, (body.writeOrigin hs hr hw).2, ?_⟩
    intro x d info cl val _ hv hi hinfo hc hpu y hy hwr
    have hx : x ∈ A := Driver.restrict_regs_isSome (fr := s.frame) (by
      change (u.frame.regs x).isSome
      rw [hv]; rfl)
    exact hfresh y hwr (hclosed A (by simp) x hx d info cl hi hinfo hc hpu y hy)
  have hnext := nativeDFG_restrict (hu.dfg_next hready hr hctx hty hstable) (hclosed B (by simp))
  have hframes : Driver.restrict v.frame B = Driver.restrict t.frame B := by
    rw [ht]
    change { s.frame with regs := (Driver.restrict { s.frame with regs := tracked } B).regs, body := rest } =
      { s.frame with regs := (Driver.restrict { s.frame with regs := full } B).regs, body := rest }
    rw [heq]
  exact hframes ▸ hnext

/-- Execute a checked native statement while tracking only CFG-available
values. The source transition itself is the original unrestricted CLIF step. -/
theorem NativeCheckedBody.projected_stmt_step {F Rd : BitVec 64 → Prop} {fn : FnCtx}
    {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {i bi : Nat} {r : LowerStmtReceipt} {s t : Clif.State} {A B : List Clif.ValueId}
    (h : NativeTraceStep body Rd env p i bi r s t)
    (hready : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      nativeStatementReadyB body stmt r = true)
    (hr : body.state.receipts[i]? = some r)
    (hflow : ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A) ∧ (∀ x ∈ B, x ∈ A ∨ x ∈ stmt.results))
    (hd : DFGCons body.ctx (Driver.restrict s.frame A))
    {ρ : Nat → CV} {w : Arm.ArmState} (hm : MR s.frame.slots s.mem w) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    ValsHeld (Driver.restrict s.frame A) (ρ ∘ gn) →
    (∀ x ∈ A, ¬ (r.before.nextVreg ≤ gn x ∧ gn x < r.after.nextVreg)) →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, r.offset, ρ, w⟩)
      (.run ⟨bi, r.offset + r.after.emitted.size, ρ', w'⟩) ∧
      ValsHeld (Driver.restrict t.frame B) (ρ' ∘ gn) ∧ MR t.frame.slots t.mem w' := by
  intro gn hheld hno
  obtain ⟨stmt, rest, vals, full, cm', hs, _, hset, ht, _, he⟩ :=
    h.transition_of_noncall fun stmt hs => (nativeStatementReadyB_sound (hready stmt hs)).2.2.2.1
  obtain ⟨hbelow, htemp, hempty, hnc, hnd, hscope, hrun⟩ :=
    nativeStatementReadyB_sound (hready stmt hs)
  obtain ⟨he', tracked, hset', hregs⟩ :=
    nativeEval_project he hset (hflow stmt hs).1 hnd (hflow stmt hs).2
  have hio : instOutcome env p (Driver.restrict s.frame A) s.mem stmt.inst =
      Clif.evalInst (Driver.restrict s.frame A) s.mem stmt.inst := by
    cases hi : stmt.inst <;> first | rfl | simp [hi, nativeNonCallB] at hnc
  obtain ⟨file, world, hstar, hvals, hmem⟩ :=
    body.stmt_step hbase hdsem hMR hctx hMRo hs hr hbelow hrun hscope htemp hempty
      (fr := Driver.restrict s.frame A) (fr' := { s.frame with regs := tracked })
      h.func hd hm h.readable (hio.trans he') hset' hnd rfl hheld
      (fun x hx => hno x (Driver.restrict_regs_isSome hx))
  rw [ht]
  refine ⟨file, world, hstar, ?_, hmem⟩
  intro x v hv
  have hv' : (Driver.restrict { s.frame with regs := tracked } B).regs x = some v := by
    rw [hregs]
    exact hv
  have hx : x ∈ B := Driver.restrict_regs_isSome (fr := { s.frame with regs := tracked })
    (by rw [hv']; rfl)
  rw [Driver.restrict_regs_of_mem hx] at hv'
  exact hvals x v hv'

/-- Compose projected statements at certified offsets without changing the source trace. -/
theorem NativeCheckedBody.projected_stmt_sequence {F Rd : BitVec 64 → Prop} {fn : FnCtx}
    {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {bi start n entry : Nat} {r : Nat → LowerStmtReceipt} {s : Nat → Clif.State}
    {A : Nat → List Clif.ValueId}
    (hready : nativeBodyReadyB body = true)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi) (hentry : 0 < n → (r 0).offset = entry)
    (htrace : ∀ j < n, NativeTraceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hflow : ∀ j < n, ∀ stmt, (Driver.nativeSourceStmts f)[start + j]? = some (bi, stmt) →
      (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A j) ∧ (∀ x ∈ A (j + 1), x ∈ A j ∨ x ∈ stmt.results))
    (hdfg : ∀ j < n, DFGCons body.ctx (Driver.restrict (s j).frame (A j)))
    (ρ : Nat → CV) (w : Arm.ArmState) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    (∀ j < n, ∀ x ∈ A j, ¬ ((r j).before.nextVreg ≤ gn x ∧ gn x < (r j).after.nextVreg)) →
    ValsHeld (Driver.restrict (s 0).frame (A 0)) (ρ ∘ gn) → MR (s 0).frame.slots (s 0).mem w →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, entry, ρ, w⟩)
      (.run ⟨bi, if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size,
        ρ', w'⟩) ∧ ValsHeld (Driver.restrict (s n).frame (A n)) (ρ' ∘ gn) ∧
      MR (s n).frame.slots (s n).mem w' := by
  intro gn hno hheld hm
  refine body.stmt_sequence bi start n entry
    (fun j => { s j with frame := Driver.restrict (s j).frame (A j) }) r hr hblock hentry
    (fun st file world => ValsHeld st.frame (file ∘ gn) ∧ MR st.frame.slots st.mem world)
    ?_ ρ w ⟨hheld, hm⟩
  intro j hj file world ⟨held, mem⟩
  exact body.projected_stmt_step hbase hdsem hMR hctx hMRo (htrace j hj)
    (fun _ hs => nativeBodyReadyB_sound hready hs (hr j hj)) (hr j hj)
    (hflow j hj) (hdfg j hj) mem held (hno j hj)

/-- Recover receipt positions and the final frame shape from original
interpreter steps without imposing DFG consistency on dead registers. -/
theorem NativeCheckedBody.trace_shape {f : Clif.Function} (body : NativeCheckedBody f)
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {bi : Nat} {b : Clif.Block} {s : Nat → Clif.State}
    (hb : f.blocks[bi]? = some b) (hready : nativeBodyReadyB body = true)
    (hbody : (s 0).frame.body = b.body) (hf : (s 0).frame.func = body.ctx.func)
    (hstep : ∀ j < b.body.length, Clif.step env p (s j) = .next (s (j + 1)))
    (hread : ∀ j < b.body.length, (s j).mem.allocs = (s 0).mem.allocs → InitIn Rd (s j).mem) :
    ∃ r : Nat → LowerStmtReceipt,
      (∀ j < b.body.length, body.state.receipts[nativeBlockStart f bi + j]? = some (r j)) ∧
      (∀ j < b.body.length,
        NativeTraceStep body Rd env p (nativeBlockStart f bi + j) bi (r j) (s j) (s (j + 1))) ∧
      (s b.body.length).frame.body = [] ∧
      (s b.body.length).frame.func = (s 0).frame.func ∧
      (s b.body.length).frame.term = (s 0).frame.term ∧
      (s b.body.length).callers = (s 0).callers := by
  classical
  let r := fun j => if hj : j < b.body.length then (body.statement_at hb hj).choose
    else ⟨0, 0, 0, body.state.st, body.state.st, [], []⟩
  have hr : ∀ j (hj : j < b.body.length),
      body.state.receipts[nativeBlockStart f bi + j]? = some (r j) :=
    fun j hj => by simpa [r, hj] using (body.statement_at hb hj).choose_spec.1
  let shape := fun j => (s j).frame.body = b.body.drop j ∧
    (s j).frame.func = (s 0).frame.func ∧ (s j).frame.term = (s 0).frame.term ∧
    (s j).callers = (s 0).callers ∧ (s j).mem.allocs = (s 0).mem.allocs
  have mkStep (j : Nat) (hj : j < b.body.length) (h : shape j) :
      NativeTraceStep body Rd env p (nativeBlockStart f bi + j) bi (r j) (s j) (s (j + 1)) :=
    ⟨⟨b.body[j], b.body.drop (j + 1), nativeSourceAt hb (List.getElem?_eq_getElem hj),
        h.1.trans (List.drop_eq_getElem_cons hj)⟩, hstep j hj, h.2.1.trans hf,
      hread j hj h.2.2.2.2⟩
  have frames : ∀ j ≤ b.body.length, shape j := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨by simpa using hbody, rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      intro hn
      have hj : j < b.body.length := by omega
      have h := ih (by omega)
      obtain ⟨_, rest, _, _, _, _, hrest, _, hnext, halloc, _⟩ :=
        (mkStep j hj h).transition hready (hr j hj)
      have he : rest = b.body.drop (j + 1) :=
        (List.cons.inj (hrest.symm.trans (h.1.trans (List.drop_eq_getElem_cons hj)))).2
      exact ⟨by rw [hnext]; exact he, by rw [hnext]; exact h.2.1,
        by rw [hnext]; exact h.2.2.1, by rw [hnext]; exact h.2.2.2.1,
        halloc.trans h.2.2.2.2⟩
  have hn := frames b.body.length (Nat.le_refl _)
  exact ⟨r, hr, fun j hj => mkStep j hj (frames j (by omega)),
    by simpa using hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩

/-- Recover per-statement receipt witnesses from an actual successful CLIF
trace, carrying DFG consistency forward from block entry. -/
theorem NativeCheckedBody.source_trace {f : Clif.Function} (body : NativeCheckedBody f)
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {bi : Nat} {b : Clif.Block} {s : Nat → Clif.State}
    (hb : f.blocks[bi]? = some b) (hready : nativeBodyReadyB body = true)
    (hbody : (s 0).frame.body = b.body) (hf : (s 0).frame.func = body.ctx.func)
    (hstep : ∀ j < b.body.length, Clif.step env p (s j) = .next (s (j + 1)))
    (hctx : nativeQCtxCheck f body.ctx = true) (htypes : nativeBodyDefsB body = true)
    (hdfg : DFGCons body.ctx (s 0).frame) (hssa : NativeBlockDFG body bi b.body.length s)
    (hread : ∀ j < b.body.length, (s j).mem.allocs = (s 0).mem.allocs → InitIn Rd (s j).mem) :
    ∃ r : Nat → LowerStmtReceipt,
      (∀ j < b.body.length, body.state.receipts[nativeBlockStart f bi + j]? = some (r j)) ∧
      (∀ j < b.body.length,
        NativeSourceStep body Rd env p (nativeBlockStart f bi + j) bi (r j) (s j) (s (j + 1))) ∧
      DFGCons body.ctx (s b.body.length).frame := by
  obtain ⟨r, hr, htrace, _⟩ := body.trace_shape hb hready hbody hf hstep hread
  have hd : ∀ j ≤ b.body.length, DFGCons body.ctx (s j).frame := by
    intro j
    induction j with
    | zero => exact fun _ => hdfg
    | succ j ih =>
      intro hn
      have hj : j < b.body.length := by omega
      have hcur : NativeSourceStep body Rd env p (nativeBlockStart f bi + j) bi
          (r j) (s j) (s (j + 1)) := ⟨htrace j hj, ih (by omega)⟩
      obtain ⟨hty, hwrites⟩ := nativeBodyDefsB_sound htypes (hr j hj)
      exact hcur.dfg_next (fun _ hs => nativeBodyReadyB_sound hready hs (hr j hj))
        (hr j hj) hctx hty (fun stmt hs =>
        ⟨(body.writeOrigin hs (hr j hj) hwrites).1,
          (body.writeOrigin hs (hr j hj) hwrites).2, hssa j hj stmt hs⟩)
  exact ⟨r, hr, fun j hj => ⟨htrace j hj, hd j (by omega)⟩, hd _ (Nat.le_refl _)⟩

/-- Check that the next statement's fresh range cannot clobber any
previous result. Only the current result destinations need inspection. -/
def nativeNextBoundB {f : Clif.Function} (body : NativeCheckedBody f)
    (r next : LowerStmtReceipt) : Bool :=
  decide (r.before.nextVreg ≤ next.before.nextVreg) &&
    (match body.ctx.insts[r.inst]? with
    | some info => info.results.all fun x => decide
        (nativeResolvedNum body.state.alias (body.state.alias.size + 1) x < next.before.nextVreg)
    | none => false)

theorem nativeNextBoundB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    {r next : LowerStmtReceipt} {i bi : Nat}
    (h : nativeNextBoundB body r next = true) (hr : body.state.receipts[i]? = some r) :
    r.before.nextVreg ≤ next.before.nextVreg ∧
    ∀ stmt, (Driver.nativeSourceStmts f)[i]? = some (bi, stmt) →
      stmt.results.all (fun x => decide
        (nativeResolvedNum body.state.alias (body.state.alias.size + 1) x < next.before.nextVreg)) = true := by
  simp only [nativeNextBoundB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun stmt hs => ?_⟩
  obtain ⟨r', info, _, hrow, _, hi, _, hres, _, _, _⟩ := body.statement hs
  rw [hr] at hrow
  cases hrow
  simpa only [hi, hres] using h.2

/-- Check the freshness watermark at every adjacent pair in a source block.
Cross-block transitions are checked by the entry and edge invariants. -/
def nativeBodyBoundsB {f : Clif.Function} (body : NativeCheckedBody f) : Bool :=
  let rs := body.state.receipts
  (List.range (rs.size - 1)).all fun j =>
    match rs[j]?, rs[j + 1]? with
    | some r, some next => r.block != next.block || nativeNextBoundB body r next
    | _, _ => false

theorem nativeBodyBoundsB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    (h : nativeBodyBoundsB body = true) {i : Nat} {r next : LowerStmtReceipt}
    (hr : body.state.receipts[i]? = some r)
    (hn : body.state.receipts[i + 1]? = some next)
    (hb : r.block = next.block) : nativeNextBoundB body r next = true := by
  have hi := (Array.getElem?_eq_some_iff.mp hn).1
  have hm : i ∈ List.range (body.state.receipts.size - 1) := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp h i hm
  simpa [hr, hn, hb] using ht

theorem nativeBodyBoundsB_sequence {f : Clif.Function} {body : NativeCheckedBody f}
    (h : nativeBodyBoundsB body = true) {start n bi : Nat} {r : Nat → LowerStmtReceipt}
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hb : ∀ j < n, (r j).block = bi) :
    ∀ j, j + 1 < n → nativeNextBoundB body (r j) (r (j + 1)) = true := by
  intro j hj
  have hj' : j < n := by omega
  exact nativeBodyBoundsB_sound h (hr j hj') (by simpa only [Nat.add_assoc] using hr (j + 1) hj)
    ((hb j hj').trans (hb (j + 1) hj).symm)

/-- Check that the indicated receipt slice starts after ABI setup and ends
at the last VCode instruction, including blocks with no statements. -/
def nativeBlockLayoutB {f : Clif.Function} (body : NativeCheckedBody f)
    (bi start entry : Nat) : Bool :=
  match f.blocks[bi]?, body.vcode.blocks[bi]? with
  | some b, some vb =>
    let rs := body.state.receipts
    let n := b.body.length
    let final := vb.insts.size - 1
    (List.range n).all (fun j => (rs[start + j]?).any (fun r => r.block == bi)) &&
      if n = 0 then entry == final
      else
        (rs[start]?).any (fun r => r.offset == entry) &&
        (rs[start + (n - 1)]?).any (fun r => r.offset + r.after.emitted.size == final)
  | _, _ => false

theorem nativeBlockLayoutB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    {bi start entry : Nat} {b : Clif.Block} {vb : VBlock}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (h : nativeBlockLayoutB body bi start entry = true) :
    let n := b.body.length
    ∃ r : Nat → LowerStmtReceipt,
      (∀ j < n, body.state.receipts[start + j]? = some (r j)) ∧
      (∀ j < n, (r j).block = bi) ∧
      (0 < n → (r 0).offset = entry) ∧
      (if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size) =
        vb.insts.size - 1 := by
  simp only [nativeBlockLayoutB, hb, hv, Bool.and_eq_true] at h
  have hr : ∀ j < b.body.length, ∃ r, body.state.receipts[start + j]? = some r ∧ r.block = bi := by
    intro j hj
    have hp := List.all_eq_true.mp h.1 j (List.mem_range.mpr hj)
    cases he : body.state.receipts[start + j]? with
    | none => simp [he] at hp
    | some r => exact ⟨r, rfl, by simpa [he] using hp⟩
  classical
  let r := fun j => if hj : j < b.body.length then (hr j hj).choose
    else ⟨0, 0, 0, body.state.st, body.state.st, [], []⟩
  have hrow : ∀ j (hj : j < b.body.length), body.state.receipts[start + j]? = some (r j) ∧
      (r j).block = bi := fun j hj => by simpa [r, hj] using (hr j hj).choose_spec
  refine ⟨r, fun j hj => (hrow j hj).1, fun j hj => (hrow j hj).2, ?_, ?_⟩
  · intro hn
    have hz : body.state.receipts[start]? = some (r 0) := by simpa using (hrow 0 hn).1
    have hend := h.2
    simp only [ite_eq_right (Nat.ne_of_gt hn), Bool.and_eq_true, hz, Option.any, beq_iff_eq] at hend
    exact hend.1
  · by_cases hn : b.body.length = 0
    · simpa [hn] using h.2
    · have hl := (hrow (b.body.length - 1) (by omega)).1
      have hend := h.2
      simp only [ite_eq_right hn, Bool.and_eq_true, hl, Option.any, beq_iff_eq]
        at hend ⊢
      exact hend.2

/-- Read both boundary offsets from the same slice used by a block trace. -/
theorem nativeBlockLayoutB_offsets {f : Clif.Function} {body : NativeCheckedBody f}
    {bi start entry : Nat} {b : Clif.Block} {vb : VBlock} {r : Nat → LowerStmtReceipt}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (h : nativeBlockLayoutB body bi start entry = true)
    (hr : ∀ j < b.body.length, body.state.receipts[start + j]? = some (r j)) :
    (∀ j < b.body.length, (r j).block = bi) ∧
    (0 < b.body.length → (r 0).offset = entry) ∧
    (if b.body.length = 0 then entry else
      (r (b.body.length - 1)).offset + (r (b.body.length - 1)).after.emitted.size) =
        vb.insts.size - 1 := by
  obtain ⟨rows, hrows, hblock, hentry, hfinal⟩ := nativeBlockLayoutB_sound hb hv h
  have he : ∀ j (hj : j < b.body.length), r j = rows j :=
    fun j hj => Option.some.inj ((hr j hj).symm.trans (hrows j hj))
  refine ⟨fun j hj => he j hj ▸ hblock j hj, fun hn => he 0 hn ▸ hentry hn, ?_⟩
  by_cases hn : b.body.length = 0
  · simpa [hn] using hfinal
  · simpa only [he (b.body.length - 1) (by omega)] using hfinal

/-- Follow a successful CLIF statement prefix to the final receipt boundary,
without imposing any condition on the block terminator. -/
theorem NativeCheckedBody.source_prefix {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (bi start n entry : Nat) (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi)
    (hentry : 0 < n → (r 0).offset = entry)
    (hready : nativeBodyReadyB body = true)
    (htrace : ∀ j < n, NativeSourceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hinitBound : 0 < n → NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      (r 0).before.nextVreg (s 0).frame.regs)
    (hnextBound : ∀ j, j + 1 < n → nativeNextBoundB body (r j) (r (j + 1)) = true)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    let stop := if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base))
      (.run ⟨bi, entry, ρ, w⟩) (.run ⟨bi, stop, ρ', w'⟩) ∧
      ValsHeld (s n).frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR (s n).frame.slots (s n).mem w' := by
  have hbelowAll : ∀ j < n, NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      (r j).before.nextVreg (s j).frame.regs := by
    intro j
    induction j with
    | zero => exact hinitBound
    | succ j ih =>
      intro hj
      have hlt : j < n := by omega
      obtain ⟨hmono, hdst⟩ := nativeNextBoundB_sound (bi := bi) (hnextBound j hj) (hr j hlt)
      exact (htrace j hlt).regsBelow hready (hr j hlt) hmono (ih hlt) hdst
  refine body.stmt_sequence bi start n entry s r hr hblock hentry
    (fun st file world => ValsHeld st.frame
      (file ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR st.frame.slots st.mem world) ?_ ρ w ⟨hheld, hm⟩
  intro j hj file world ⟨hheld, hm⟩
  have h := htrace j hj
  obtain ⟨stmt, rest, hs, hbody⟩ := h.source
  obtain ⟨hbelow, htemp, hempty, hnc, hnd, hscope, hrun⟩ :=
    nativeStatementReadyB_sound (nativeBodyReadyB_sound hready hs (hr j hj))
  exact body.stmt_source_step hbase hdsem hMR hctx hMRo hs (hr j hj) hbelow hrun hscope
    htemp hempty hbody hnc h.step hnd h.func h.dfg hm h.readable hheld
    (hbelowAll j hj).noClobber

/-- A checked return block follows the supplied successful CLIF trace.
Unlike `block_return`, this requires no VCode simulation callback. -/
theorem NativeCheckedBody.source_block_return {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (bi start n entry : Nat) (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi)
    (hentry : 0 < n → (r 0).offset = entry)
    (hready : nativeBodyReadyB body = true)
    (htrace : ∀ j < n, NativeSourceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hinitBound : 0 < n → NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      (r 0).before.nextVreg (s 0).frame.regs)
    (hnextBound : ∀ j, j + 1 < n → nativeNextBoundB body (r j) (r (j + 1)) = true)
    {b : Clif.Block} {xs : List Nat} {vb : VBlock} {vals : List Clif.Val}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .ret xs) (hv : body.vcode.blocks[bi]? = some vb)
    (hexit : (if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size) =
      vb.insts.size - 1)
    (hc : nativeReturnB f body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    (hvals : (s n).frame.getMany (xs ++ sretRet f) = .ok vals)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    ∃ outs w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, entry, ρ, w⟩) (.ret outs w') ∧
      MR (s n).frame.slots (s n).mem w' ∧ outs.length = vals.length ∧
      ∀ (j : Nat) v, vals[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  obtain ⟨ρ', w', hp, hheld', hmem⟩ :=
    body.source_prefix hbase hdsem hMR hctx hMRo bi start n entry s r hr hblock hentry
      hready htrace hinitBound hnextBound ρ w hheld hm
  rw [hexit] at hp
  obtain ⟨outs, hstep, hlen, hres⟩ :=
    nativeReturn_source_values hret body hb ht hv hc ρ' w' hvals VHolds hheld'
  exact ⟨outs, w', hp.trans (Star.single hstep), hmem, hlen, hres⟩

/-- Run an original CLIF block's statement prefix to the checked VCode
terminator. The trace positions and lowering boundaries are derived here. -/
theorem NativeCheckedBody.checked_prefix {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {bi entry : Nat} {b : Clif.Block} {vb : VBlock} {s : Nat → Clif.State}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hlayout : nativeBlockLayoutB body bi (nativeBlockStart f bi) entry = true)
    (hready : nativeBodyReadyB body = true) (hbounds : nativeBodyBoundsB body = true)
    (hbody : (s 0).frame.body = b.body) (hf : (s 0).frame.func = f) (ht : (s 0).frame.term = b.term)
    (hstep : ∀ j < b.body.length, Clif.step env p (s j) = .next (s (j + 1)))
    (htypes : nativeBodyDefsB body = true)
    (hdfg : DFGCons body.ctx (s 0).frame) (hssa : NativeBlockDFG body bi b.body.length s)
    (hread : ∀ j < b.body.length, (s j).mem.allocs = (s 0).mem.allocs → InitIn Rd (s j).mem)
    (hbound : 0 < b.body.length → ∀ r,
      body.state.receipts[nativeBlockStart f bi]? = some r →
      NativeRegsBelow (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
        r.before.nextVreg (s 0).frame.regs)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    let dst := s b.body.length
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base))
      (.run ⟨bi, entry, ρ, w⟩) (.run ⟨bi, vb.insts.size - 1, ρ', w'⟩) ∧
      ValsHeld dst.frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR dst.frame.slots dst.mem w' ∧ dst.frame.body = [] ∧ dst.frame.func = f ∧
      dst.frame.term = b.term ∧ DFGCons body.ctx dst.frame := by
  have hfctx := hf.trans (nativeQCtxCheck_sound hctx).func.symm
  obtain ⟨r, hr, htrace, hdfg'⟩ :=
    body.source_trace hb hready hbody hfctx hstep hctx htypes hdfg hssa hread
  obtain ⟨hblock, hentry, hfinal⟩ := nativeBlockLayoutB_offsets hb hv hlayout hr
  have hinit : 0 < b.body.length →
      NativeRegsBelow (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
        (r 0).before.nextVreg (s 0).frame.regs :=
    fun hn => hbound hn (r 0) (by simpa using hr 0 hn)
  obtain ⟨ρ', w', hp, hh, hw⟩ :=
    body.source_prefix hbase hdsem hMR hctx hMRo bi (nativeBlockStart f bi) b.body.length entry
      s r hr hblock hentry hready htrace hinit (nativeBodyBoundsB_sequence hbounds hr hblock)
      ρ w hheld hm
  rw [hfinal] at hp
  obtain ⟨hempty, hfunc, hterm⟩ := nativeTrace_term hready hr htrace (by rw [hbody])
  exact ⟨ρ', w', hp, hh, hw, hempty, hfunc.trans hf, hterm.trans ht, hdfg'⟩

/-- Run a checked return block from the original source steps and expose the
ABI results, including the hidden sret values when present. -/
theorem NativeCheckedBody.checked_return {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {bi entry : Nat} {b : Clif.Block} {vb : VBlock} {s : Nat → Clif.State}
    {xs : List Nat} {vals shadow : List Clif.Val} {cm : Clif.Mem}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hlayout : nativeBlockLayoutB body bi (nativeBlockStart f bi) entry = true)
    (hready : nativeBodyReadyB body = true) (hbounds : nativeBodyBoundsB body = true)
    (hbody : (s 0).frame.body = b.body) (hf : (s 0).frame.func = f) (ht : (s 0).frame.term = b.term)
    (hstep : ∀ j < b.body.length, Clif.step env p (s j) = .next (s (j + 1)))
    (htypes : nativeBodyDefsB body = true)
    (hdfg : DFGCons body.ctx (s 0).frame) (hssa : NativeBlockDFG body bi b.body.length s)
    (hread : ∀ j < b.body.length, (s j).mem.allocs = (s 0).mem.allocs → InitIn Rd (s j).mem)
    (hbound : 0 < b.body.length → ∀ r,
      body.state.receipts[nativeBlockStart f bi]? = some r →
      NativeRegsBelow (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
        r.before.nextVreg (s 0).frame.regs)
    (hterm : b.term = .ret xs)
    (hc : nativeReturnB f body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    (hcallers : (s b.body.length).callers = [])
    (hdone : Clif.step env p (s b.body.length) = .done vals cm)
    (hshadow : (s b.body.length).frame.getMany (sretRet f) = .ok shadow)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    ∃ outs w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, entry, ρ, w⟩) (.ret outs w') ∧
      MR (s b.body.length).frame.slots (s b.body.length).mem w' ∧
      cm = ((s b.body.length).mem.free ((s b.body.length).frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  obtain ⟨ρ', w', hp, hh, hm', hempty, _, hsourceTerm, _⟩ :=
    body.checked_prefix hbase hdsem hMR hctx hMRo hb hv hlayout hready hbounds
      hbody hf ht hstep htypes hdfg hssa hread hbound ρ w hheld hm
  have hdone' : Clif.stepTerm env p (s b.body.length) (.ret xs) = .done vals cm := by
    simpa only [Clif.step, hempty, hsourceTerm, hterm] using hdone
  obtain ⟨hvals, hmem⟩ := (Driver.stepTerm_ret hcallers).2.2 _ _ hdone'
  have habi := Driver.getMany_append hvals hshadow
  obtain ⟨outs, hnext, hlen, hout⟩ :=
    nativeReturn_source_values hret body hb hterm hv hc ρ' w' habi VHolds hh
  exact ⟨outs, w', hp.trans (Star.single hnext), hm', hmem, hlen, hout⟩

/-- Return directly from a CFG-projected register file. All ABI operands,
including the hidden sret values, must remain available. -/
theorem NativeCheckedBody.projected_term_return {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} (body : NativeCheckedBody f)
    {bi : Nat} {b : Clif.Block} {vb : VBlock} {s : Clif.State} {A xs : List Nat}
    {vals shadow : List Clif.Val} {cm : Clif.Mem}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hterm : b.term = .ret xs) (ht : s.frame.term = b.term) (hempty : s.frame.body = [])
    (hc : nativeReturnB f body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    (hcallers : s.callers = []) (hdone : Clif.step env p s = .done vals cm)
    (hshadow : s.frame.getMany (sretRet f) = .ok shadow)
    (hargs : ∀ x ∈ xs ++ sretRet f, x ∈ A) (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (Driver.restrict s.frame A)
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1))) :
    ∃ outs, VStep body.vcode (nativeQSem F Rd fn base) (.run ⟨bi, vb.insts.size - 1, ρ, w⟩)
        (.ret outs w) ∧ cm = (s.mem.free (s.frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  have hd : Clif.stepTerm env p s (.ret xs) = .done vals cm := by
    simpa only [Clif.step, hempty, ht, hterm] using hdone
  obtain ⟨hvals, hmem⟩ := (Driver.stepTerm_ret hcallers).2.2 _ _ hd
  have habi : (Driver.restrict s.frame A).getMany (xs ++ sretRet f) = .ok (vals ++ shadow) :=
    (Driver.getMany_congr (fun x hx => Driver.restrict_regs_of_mem (hargs x hx))).trans
      (Driver.getMany_append hvals hshadow)
  obtain ⟨outs, hstep, hlen, hout⟩ :=
    nativeReturn_source_values hret body hb hterm hv hc ρ w habi VHolds hheld
  exact ⟨outs, hstep, hmem, hlen, hout⟩

end E2E
