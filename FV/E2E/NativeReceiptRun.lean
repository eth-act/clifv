import FV.E2E.NativeReceiptEdge

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- A source block trace with the local invariants needed by native lowering.
The receipt positions are recovered from the original block, not stored here. -/
structure NativeRunBlock {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (env : Clif.Env) (p : Clif.Program)
    (bi entry : Nat) (s : Clif.State) where
  block : Clif.Block
  code : VBlock
  trace : Nat → Clif.State
  starts : trace 0 = s
  source : f.blocks[bi]? = some block
  lowered : body.vcode.blocks[bi]? = some code
  layout : nativeBlockLayoutB body bi (nativeBlockStart f bi) entry = true
  term : nativeBlockTermB body bi = true
  sourceBody : s.frame.body = block.body
  func : s.frame.func = f
  sourceTerm : s.frame.term = block.term
  steps : ∀ j < block.body.length, Clif.step env p (trace j) = .next (trace (j + 1))
  dfg : DFGCons body.ctx s.frame
  writes : NativeBlockDFG body bi block.body.length trace
  readable : ∀ j < block.body.length, (trace j).mem.allocs = s.mem.allocs → InitIn Rd (trace j).mem
  bound : 0 < block.body.length → ∀ r, body.state.receipts[nativeBlockStart f bi]? = some r →
    NativeRegsBelow (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      r.before.nextVreg s.frame.regs
  callers : s.callers = []

/-- Statements admitted by the native body receipt do not push or pop a
CLIF activation. The caller stack at the end of the segment is determined
by its initial state. -/
theorem NativeRunBlock.callers_eq {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {bi entry : Nat} {s : Clif.State} (seg : NativeRunBlock body Rd env p bi entry s)
    (hready : nativeBodyReadyB body = true) (hctx : nativeQCtxCheck f body.ctx = true)
    (hdefs : nativeBodyDefsB body = true) (hf : f = body.ctx.func) :
    (seg.trace seg.block.body.length).callers = s.callers := by
  obtain ⟨r, hr, hsteps, _⟩ := body.source_trace seg.source hready
    (by simpa only [seg.starts] using seg.sourceBody)
    (by simpa only [seg.starts] using seg.func.trans hf) seg.steps hctx hdefs
    (by simpa only [seg.starts] using seg.dfg) seg.writes
    (by simpa only [seg.starts] using seg.readable)
  have h : ∀ j ≤ seg.block.body.length, (seg.trace j).callers = s.callers := by
    intro j
    induction j with
    | zero => intro _; rw [seg.starts]
    | succ j ih =>
      intro hj
      have hlt : j < seg.block.body.length := by omega
      obtain ⟨_, _, _, _, _, _, _, _, he, _, _⟩ :=
        (hsteps j hlt).transition hready (hr j hlt)
      rw [he]
      exact ih (by omega)
  exact h _ (Nat.le_refl _)

/-- Successful source activations, partitioned at block edges. The recursive
case records the selected CLIF destination; no machine steps are premises. -/
inductive NativeRunTrace {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (env : Clif.Env) (p : Clif.Program) :
    Nat → Nat → Clif.State → List Clif.Val → List Clif.Val → Clif.Mem → Clif.State → Prop
  | ret {bi entry s vals shadow cm xs} (seg : NativeRunBlock body Rd env p bi entry s)
      (term : seg.block.term = .ret xs)
      (done : Clif.step env p (seg.trace seg.block.body.length) = .done vals cm)
      (hidden : (seg.trace seg.block.body.length).frame.getMany (sretRet f) = .ok shadow) :
      NativeRunTrace body Rd env p bi entry s vals shadow cm (seg.trace seg.block.body.length)
  | next {bi entry ti s t vals shadow cm final call} (seg : NativeRunBlock body Rd env p bi entry s)
      (step : Clif.step env p (seg.trace seg.block.body.length) = .next t)
      (selected : NativeSourceEdge (seg.trace seg.block.body.length).frame call)
      (dest : Driver.blockIdx? f call.block = some ti)
      (rest : NativeRunTrace body Rd env p ti 0 t vals shadow cm final) :
      NativeRunTrace body Rd env p bi entry s vals shadow cm final

/-- Compose the checked lowering across every block of a returning source
activation. This result is at VCode level and uses the supplied source invariants. -/
theorem NativeRunTrace.refines {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} {body : NativeCheckedBody f}
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (htypes : nativeBodyDefsB body = true)
    (hbounds : nativeBodyBoundsB body = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    {bi entry : Nat} {s final : Clif.State} {vals shadow : List Clif.Val} {cm : Clif.Mem}
    (h : NativeRunTrace body Rd env p bi entry s vals shadow cm final)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (held : ValsHeld s.frame (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (mem : MR s.frame.slots s.mem w) :
    ∃ outs w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, entry, ρ, w⟩) (.ret outs w') ∧
      MR final.frame.slots final.mem w' ∧ cm = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  induction h generalizing ρ w with
  | @ret blockIndex _ _ _ _ _ _ seg hterm hd hs =>
    have hb : (seg.trace 0).frame.body = seg.block.body := by simpa only [seg.starts] using seg.sourceBody
    have hf : (seg.trace 0).frame.func = f := by simpa only [seg.starts] using seg.func
    have ht : (seg.trace 0).frame.term = seg.block.term := by simpa only [seg.starts] using seg.sourceTerm
    have hdfg : DFGCons body.ctx (seg.trace 0).frame := by simpa only [seg.starts] using seg.dfg
    have hin : ValsHeld (seg.trace 0).frame
        (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) := by simpa only [seg.starts] using held
    have hm : MR (seg.trace 0).frame.slots (seg.trace 0).mem w := by simpa only [seg.starts] using mem
    have hc : nativeReturnB f body.vcode
        (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) blockIndex = true := by
      simpa only [nativeBlockTermB, seg.source, hterm] using seg.term
    exact body.checked_return hbase hdsem hMR hctx hMRo seg.source seg.lowered seg.layout
      hready hbounds hb hf ht seg.steps htypes hdfg seg.writes
      (by simpa only [seg.starts] using seg.readable) (by simpa only [seg.starts] using seg.bound)
      hterm hc hret ((seg.callers_eq hready hctx htypes (nativeQCtxCheck_sound hctx).func.symm).trans
        seg.callers) hd hs ρ w hin hm
  | next seg hs hselected hdest rest ih =>
    obtain ⟨ti, file, world, _, _, _, hi, _, hselected', _, _, _, _, _, hstep, hheld, hmem⟩ :=
      body.checked_next hbase hdsem hMR hctx hMRo seg.source seg.lowered seg.layout hready hbounds
        (by simpa only [seg.starts] using seg.sourceBody) (by simpa only [seg.starts] using seg.func)
        (by simpa only [seg.starts] using seg.sourceTerm) seg.steps htypes
        (by simpa only [seg.starts] using seg.dfg) seg.writes (by simpa only [seg.starts] using seg.readable)
        (by simpa only [seg.starts] using seg.bound) seg.term
        ((seg.callers_eq hready hctx htypes (nativeQCtxCheck_sound hctx).func.symm).trans seg.callers)
        hs ρ w
        (by simpa only [seg.starts] using held) (by simpa only [seg.starts] using mem)
    have hti := Option.some.inj (hi.symm.trans ((hselected'.unique hselected).symm ▸ hdest))
    subst ti
    obtain ⟨outs, w', hrest, hfinal, hfree, hlen, hvals⟩ := ih file world hheld hmem
    exact ⟨outs, w', hstep.trans hrest, hfinal, hfree, hlen, hvals⟩

private theorem nativeRunLoop_prefix {env : Clif.Env} {p : Clif.Program}
    {trace : Nat → Clif.State} {n : Nat}
    (steps : ∀ j < n, Clif.step env p (trace j) = .next (trace (j + 1))) (fuel : Nat) :
    Clif.runLoop env p (n + fuel) (trace 0) = Clif.runLoop env p fuel (trace n) := by
  have aux : ∀ k j, j + k ≤ n →
      Clif.runLoop env p (k + fuel) (trace j) = Clif.runLoop env p fuel (trace (j + k)) := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj
      have hs := steps j (by omega)
      rw [show k + 1 + fuel = (k + fuel) + 1 by omega, Clif.runLoop_succ, hs]
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (j + 1) (by omega)
  simpa only [Nat.zero_add] using aux n 0 (by omega)

/-- The certified segmentation is a returning execution of the original
CLIF interpreter, not a separate block-level source semantics. -/
theorem NativeRunTrace.source_returns {Rd : BitVec 64 → Prop}
    {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {body : NativeCheckedBody f}
    {bi entry : Nat} {s final : Clif.State} {vals shadow : List Clif.Val} {cm : Clif.Mem}
    (h : NativeRunTrace body Rd env p bi entry s vals shadow cm final) :
    ∃ fuel, Clif.runLoop env p fuel s = .returned vals cm := by
  induction h with
  | ret seg _ hd _ =>
    refine ⟨seg.block.body.length + 1, ?_⟩
    calc
      _ = Clif.runLoop env p (seg.block.body.length + 1) (seg.trace 0) :=
        congrArg (Clif.runLoop env p (seg.block.body.length + 1)) seg.starts.symm
      _ = _ := by rw [nativeRunLoop_prefix seg.steps, Clif.runLoop_succ, hd]
  | next seg hs _ _ _ ih =>
    obtain ⟨fuel, hfuel⟩ := ih
    refine ⟨seg.block.body.length + (fuel + 1), ?_⟩
    calc
      _ = Clif.runLoop env p (seg.block.body.length + (fuel + 1)) (seg.trace 0) :=
        congrArg (Clif.runLoop env p (seg.block.body.length + (fuel + 1))) seg.starts.symm
      _ = _ := by rw [nativeRunLoop_prefix seg.steps, Clif.runLoop_succ, hs]; exact hfuel

/-- The certified VCode run starts before the native ABI setup and corresponds
to `runWith` on the original function and arguments. -/
theorem NativeRunTrace.refines_entry {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} {body : NativeCheckedBody f}
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hM : MemRefines F fn.slotBase syms base) (hFP : MemRefinesFP (fun _ => True) F fn.slotBase base)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (htypes : nativeBodyDefsB body = true)
    (hbounds : nativeBodyBoundsB body = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    {name : String} {args vals shadow : List Clif.Val} {cm cm' resultMem : Clif.Mem}
    {fr : Clif.Frame} {final : Clif.State} {dests : List Nat} {locs : List ArgLoc}
    {area : Nat} {pins : List (Reg × Reg)}
    (hfun : p.func? name = some f) (henter : Clif.enterFunc f args cm = .ok (fr, cm'))
    (hcheck : nativeEntryStaticB f body.ctx
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) body.vcode
      locs area dests pins = true)
    (hfixed : dests.all (fun d =>
      nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d) = true)
    (h : NativeRunTrace body Rd env p 0 (1 + (nativeStackSchedule dests locs args).length)
      ⟨fr, [], cm'⟩ vals shadow resultMem final)
    (ρ : Nat → CV) (w : Arm.ArmState) (hargs : NativeQArgsAtEntry F f.sig args w)
    (hread : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hm : MR fr.slots cm' w) :
    (∃ fuel, Clif.runWith env p name args cm fuel = .returned vals resultMem) ∧
    ∃ outs w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨0, 0, ρ, w⟩) (.ret outs w') ∧
      MR final.frame.slots final.mem w' ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  obtain ⟨fuel, hsource⟩ := h.source_returns
  have hinit : Clif.initState p name args cm = .ok ⟨fr, [], cm'⟩ := by
    simp [Clif.initState, hfun, henter, Clif.Res.ofOption, Clif.Res.ok_bind, Clif.Res.pure_eq]
  refine ⟨⟨fuel, by simpa only [Clif.runWith, hinit] using hsource⟩, ?_⟩
  obtain ⟨b, regs, hb, _, _, hset, _, hframe⟩ := Opt.enterFunc_ok henter
  have hd := (nativeEntryStaticB_sound hcheck).2.2.2.1
  change f.blocks.head? = some b at hb
  have hdest : b.params.map Prod.fst = dests := by simpa [hb] using hd
  have hregs : Clif.Regs.empty.setMany dests args = some fr.regs := by
    rw [← hdest, hframe]
    exact hset
  obtain ⟨file, world, hprefix, hh, hw⟩ :=
    body.entry_to_body (s := ⟨fr, [], cm'⟩) (ρ := ρ) hM hFP hMR hdsem
      hregs hargs hread hcheck hfixed hm
  obtain ⟨outs, w', hrun, hmem, hfree, hlen, hvals⟩ :=
    h.refines hbase hdsem hMR hctx hMRo hready htypes hbounds hret file world hh hw
  exact ⟨outs, w', hprefix.trans hrun, hmem, hfree, hlen, hvals⟩

end E2E
