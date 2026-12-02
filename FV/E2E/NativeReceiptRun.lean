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

/-- Reach the checked terminator of an original source block while tracking
only CFG-available registers at each point. -/
theorem NativeCheckedBody.projected_prefix {F Rd : BitVec 64 → Prop} {fn : FnCtx}
    {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {bi entry : Nat} {b : Clif.Block} {vb : VBlock} {s : Nat → Clif.State}
    {A : Nat → List Clif.ValueId}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hlayout : nativeBlockLayoutB body bi (nativeBlockStart f bi) entry = true)
    (hready : nativeBodyReadyB body = true) (hdefs : nativeBodyDefsB body = true)
    (hbody : (s 0).frame.body = b.body) (hf : (s 0).frame.func = f) (ht : (s 0).frame.term = b.term)
    (hstep : ∀ j < b.body.length, Clif.step env p (s j) = .next (s (j + 1)))
    (hread : ∀ j < b.body.length, (s j).mem.allocs = (s 0).mem.allocs → InitIn Rd (s j).mem)
    (hflow : ∀ j < b.body.length, ∀ stmt,
      (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) →
      (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A j) ∧ (∀ x ∈ A (j + 1), x ∈ A j ∨ x ∈ stmt.results) ∧
      (∀ x ∈ stmt.results, x ∉ A j))
    (hclosed : ∀ j ≤ b.body.length, ∀ x ∈ A j, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A j)
    (hdfg : DFGCons body.ctx (Driver.restrict (s 0).frame (A 0)))
    (ρ : Nat → CV) (w : Arm.ArmState) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    let dst := s b.body.length
    (∀ j < b.body.length, ∀ r, body.state.receipts[nativeBlockStart f bi + j]? = some r →
      ∀ x ∈ A j, gn x < r.before.nextVreg) →
    ValsHeld (Driver.restrict (s 0).frame (A 0)) (ρ ∘ gn) → MR (s 0).frame.slots (s 0).mem w →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base))
      (.run ⟨bi, entry, ρ, w⟩) (.run ⟨bi, vb.insts.size - 1, ρ', w'⟩) ∧
      ValsHeld (Driver.restrict dst.frame (A b.body.length)) (ρ' ∘ gn) ∧
      MR dst.frame.slots dst.mem w' ∧ dst.frame.body = [] ∧ dst.frame.func = f ∧
      dst.frame.term = b.term ∧ dst.callers = (s 0).callers ∧
      DFGCons body.ctx (Driver.restrict dst.frame (A b.body.length)) := by
  intro gn dst hbound hheld hm
  obtain ⟨r, hr, htrace, he, hfunc, hterm, hcaller⟩ :=
    body.trace_shape hb hready hbody (hf.trans (nativeQCtxCheck_sound hctx).func.symm) hstep hread
  have hd : ∀ j ≤ b.body.length, DFGCons body.ctx (Driver.restrict (s j).frame (A j)) := by
    intro j
    induction j with
    | zero => exact fun _ => hdfg
    | succ j ih =>
      intro hj
      have hlt : j < b.body.length := by omega
      refine (htrace j hlt).projectDFG hready hctx hdefs (hr j hlt) (ih (by omega)) ?_ (hflow j hlt)
      intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hclosed j (by omega)
      · exact hclosed (j + 1) hj
  obtain ⟨hblock, hentry, hfinal⟩ := nativeBlockLayoutB_offsets hb hv hlayout hr
  obtain ⟨file, world, hp, hh, hw⟩ := body.projected_stmt_sequence hbase hdsem hMR hctx hMRo
    hready hr hblock hentry htrace (fun j hj stmt hs => ⟨(hflow j hj stmt hs).1, (hflow j hj stmt hs).2.1⟩)
    (fun j hj => hd j (by omega)) ρ w
    (fun j hj x hx hbad => (Nat.not_le_of_lt (hbound j hj _ (hr j hj) x hx)) hbad.1) hheld hm
  rw [hfinal] at hp
  exact ⟨file, world, hp, hh, hw, he, hfunc.trans hf, hterm.trans ht, hcaller, hd _ (Nat.le_refl _)⟩

/-- Check local available-set transfer against the original statement.
Results cannot already be tracked, and newly tracked values must be produced
by the statement. -/
def nativeProjectedFlowB (stmt : Clif.Stmt) (before after : List Clif.ValueId) : Bool :=
  (Driver.instArgs stmt.inst).all before.contains &&
  after.all (fun x => before.contains x || stmt.results.contains x) &&
  stmt.results.all (fun x => !before.contains x)

theorem nativeProjectedFlowB_sound {stmt : Clif.Stmt} {before after : List Clif.ValueId}
    (h : nativeProjectedFlowB stmt before after = true) :
    (∀ x ∈ Driver.instArgs stmt.inst, x ∈ before) ∧
    (∀ x ∈ after, x ∈ before ∨ x ∈ stmt.results) ∧ (∀ x ∈ stmt.results, x ∉ before) := by
  simp only [nativeProjectedFlowB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, fun x hx hm =>
    (h.2 x hx).symm.trans (List.contains_iff_mem.mpr hm) |> Bool.noConfusion⟩

/-- Check that keeping a pure definition also keeps every original operand
that evaluating the definition may read. -/
def nativeProjectedClosedB (ctx : Ctx) (live : List Clif.ValueId) : Bool :=
  live.all fun x =>
    match ctx.defInst? x with
    | none => true
    | some d =>
      match ctx.insts[d]? with
      | none => true
      | some info =>
        match info.clif with
        | none => true
        | some cl => !pureInst cl || (Driver.instArgs cl).all live.contains

theorem nativeProjectedClosedB_sound {ctx : Ctx} {live : List Clif.ValueId}
    (h : nativeProjectedClosedB ctx live = true) :
    ∀ x ∈ live, ∀ d info cl, ctx.defInst? x = some d → ctx.insts[d]? = some info →
      info.clif = some cl → pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ live := by
  intro x hx d info cl hd hi hc hp
  have hx' := List.all_eq_true.mp h x hx
  simpa only [hd, hi, hc, hp, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.contains_iff_mem] using hx'

/-- Check available edge operands, predecessor retention and parameter writes. -/
def nativeProjectedEdgeB (ctx : Ctx) (call : Clif.BlockCall) (target : Clif.Block)
    (before after : List Clif.ValueId) : Bool :=
  let params := target.params.map Prod.fst
  call.args.all before.contains &&
    after.all (fun x => params.contains x || (before.contains x &&
      match ((ctx.defInst? x).bind (fun d => ctx.insts[d]?)).bind IInfo.clif with
      | none => true
      | some cl => !pureInst cl || (Driver.instArgs cl).all (fun y => !params.contains y)))

theorem nativeProjectedEdgeB_sound {ctx : Ctx} {call : Clif.BlockCall} {target : Clif.Block}
    {before after : List Clif.ValueId} (h : nativeProjectedEdgeB ctx call target before after = true)
    (hc : nativeProjectedClosedB ctx after = true) :
    (∀ x ∈ call.args, x ∈ before) ∧
    (∀ x ∈ after, x ∈ before ∨ x ∈ target.params.map Prod.fst) ∧
    (∀ x ∈ after, x ∉ target.params.map Prod.fst → ∀ d info cl,
      ctx.defInst? x = some d → ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ after ∧ y ∉ target.params.map Prod.fst) := by
  simp only [nativeProjectedEdgeB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hargs, hlive⟩ := h
  refine ⟨fun x hx => List.contains_iff_mem.mp (hargs x hx), ?_, ?_⟩
  · intro x hx
    have hl := hlive x hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hl
    exact hl.elim Or.inr (fun hi => Or.inl hi.1)
  · intro x hx hn d info cl hd hi hcl hp y hy
    have hl := hlive x hx
    have hnone : (target.params.map Prod.fst).contains x = false := by
      cases he : (target.params.map Prod.fst).contains x
      · rfl
      · exact (hn (List.contains_iff_mem.mp he)).elim
    simp only [hnone, Bool.false_or, hd, hi, hcl, Option.bind_some, hp, Bool.not_true,
      Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hl
    exact ⟨nativeProjectedClosedB_sound hc x hx d info cl hd hi hcl hp y hy,
      fun hy' => Bool.noConfusion ((hl.2 y hy).symm.trans (List.contains_iff_mem.mpr hy'))⟩

/-- Source-side certificate for a block whose machine simulation tracks only
the registers admitted by a CFG availability map. -/
structure NativeProjectedBlock {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (env : Clif.Env) (p : Clif.Program)
    (A : Nat → Nat → List Clif.ValueId) (bi entry : Nat) (s : Clif.State) where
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
  readable : ∀ j < block.body.length, (trace j).mem.allocs = s.mem.allocs → InitIn Rd (trace j).mem
  flow : ∀ j < block.body.length, ∀ stmt,
    (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) →
    (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A bi j) ∧
    (∀ x ∈ A bi (j + 1), x ∈ A bi j ∨ x ∈ stmt.results) ∧
    (∀ x ∈ stmt.results, x ∉ A bi j)
  closed : ∀ j ≤ block.body.length, ∀ x ∈ A bi j, ∀ d info cl,
    body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
    pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A bi j
  bound : ∀ j < block.body.length, ∀ r, body.state.receipts[nativeBlockStart f bi + j]? = some r →
    ∀ x ∈ A bi j, nativeResolvedNum body.state.alias (body.state.alias.size + 1) x < r.before.nextVreg
  callers : s.callers = []

inductive NativeProjectedRun {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (env : Clif.Env) (p : Clif.Program) (A : Nat → Nat → List Clif.ValueId) :
    Nat → Nat → Clif.State → List Clif.Val → List Clif.Val → Clif.Mem → Clif.State → Prop
  | ret {bi entry s vals shadow cm xs} (seg : NativeProjectedBlock body Rd env p A bi entry s)
      (term : seg.block.term = .ret xs)
      (done : Clif.step env p (seg.trace seg.block.body.length) = .done vals cm)
      (hidden : (seg.trace seg.block.body.length).frame.getMany (sretRet f) = .ok shadow)
      (available : ∀ x ∈ xs ++ sretRet f, x ∈ A bi seg.block.body.length) :
      NativeProjectedRun body Rd env p A bi entry s vals shadow cm (seg.trace seg.block.body.length)
  | next {bi entry ti s t vals shadow cm final call target}
      (seg : NativeProjectedBlock body Rd env p A bi entry s)
      (step : Clif.step env p (seg.trace seg.block.body.length) = .next t)
      (selected : NativeSourceEdge (seg.trace seg.block.body.length).frame call)
      (dest : Driver.blockIdx? f call.block = some ti)
      (source : f.blocks[ti]? = some target) (distinct : (target.params.map Prod.fst).Nodup)
      (cond : ∀ x yes no, seg.block.term = .brif x yes no → x ∈ A bi seg.block.body.length)
      (args : ∀ x ∈ call.args, x ∈ A bi seg.block.body.length)
      (keep : ∀ x ∈ A ti 0, x ∈ A bi seg.block.body.length ∨ x ∈ target.params.map Prod.fst)
      (params : nativeEntryDFGB body.ctx target = true)
      (stable : ∀ x ∈ A ti 0, x ∉ target.params.map Prod.fst → ∀ d info cl,
        body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
        pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A ti 0 ∧ y ∉ target.params.map Prod.fst)
      (rest : NativeProjectedRun body Rd env p A ti 0 t vals shadow cm final) :
      NativeProjectedRun body Rd env p A bi entry s vals shadow cm final

theorem NativeProjectedRun.refines {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} {body : NativeCheckedBody f} {A : Nat → Nat → List Clif.ValueId}
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (hdefs : nativeBodyDefsB body = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    {bi entry : Nat} {s final : Clif.State} {vals shadow : List Clif.Val} {cm : Clif.Mem}
    (h : NativeProjectedRun body Rd env p A bi entry s vals shadow cm final)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (held : ValsHeld (Driver.restrict s.frame (A bi 0))
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (dfg : DFGCons body.ctx (Driver.restrict s.frame (A bi 0)))
    (mem : MR s.frame.slots s.mem w) :
    ∃ outs w', Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, entry, ρ, w⟩) (.ret outs w') ∧
      MR final.frame.slots final.mem w' ∧ cm = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  have runPrefix {k e : Nat} {u : Clif.State} (seg : NativeProjectedBlock body Rd env p A k e u)
      (file : Nat → CV) (world : Arm.ArmState) (hh : ValsHeld (Driver.restrict u.frame (A k 0))
        (file ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
      (hdfg : DFGCons body.ctx (Driver.restrict u.frame (A k 0)))
      (hm : MR u.frame.slots u.mem world) :=
    body.projected_prefix hbase hdsem hMR hctx hMRo seg.source seg.lowered seg.layout hready hdefs
      (by simpa only [seg.starts] using seg.sourceBody) (by simpa only [seg.starts] using seg.func)
      (by simpa only [seg.starts] using seg.sourceTerm) seg.steps
      (by simpa only [seg.starts] using seg.readable) seg.flow seg.closed
      (by simpa only [seg.starts] using hdfg)
      file world seg.bound (by simpa only [seg.starts] using hh) (by simpa only [seg.starts] using hm)
  induction h generalizing ρ w with
  | @ret k _ _ _ _ _ _ seg hterm hdone hhidden havail =>
    obtain ⟨file, world, hp, hh, hm, he, _, ht, hs, _⟩ := runPrefix seg ρ w held dfg mem
    have hc : nativeReturnB f body.vcode
        (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) k = true := by
      simpa only [nativeBlockTermB, seg.source, hterm] using seg.term
    have hstack := hs.trans (by simpa only [seg.starts] using seg.callers)
    obtain ⟨outs, hr, hcm, hlen, hout⟩ :=
      body.projected_term_return seg.source seg.lowered hterm ht he hc hret hstack hdone hhidden
        havail file world hh
    exact ⟨outs, world, hp.trans (Star.single hr), hm, hcm, hlen, hout⟩
  | next seg hstep hsel hdest htgt hnd hcond hargs hkeep hparams hstable rest ih =>
    obtain ⟨file, world, hp, hh, hm, he, hf, ht, hs, hd⟩ := runPrefix seg ρ w held dfg mem
    have hstack := hs.trans (by simpa only [seg.starts] using seg.callers)
    obtain ⟨file', world', hedge, hh', hm'⟩ := body.projected_term_next hbase hdsem hMR hctx
      seg.source seg.lowered seg.term hf he ht hstack hstep hsel hdest htgt hnd
      (fun x y n hc => hcond x y n (ht.symm.trans hc)) hargs hkeep
      hd file world hh hm
    obtain ⟨henter, _, _⟩ := nativeEdge_source he hsel hstep
    have htarget := hf ▸ nativeBlock_lookup hdest htgt
    have hd' := nativeEdge_projectDFG henter htarget hnd hparams hd
      (fun x hx hn => (hkeep x hx).resolve_right hn) hstable
    obtain ⟨outs, world'', hr, hmem, hcm, hlen, hout⟩ := ih file' world' hh' hd' hm'
    exact ⟨outs, world'', hp.trans (hedge.trans hr), hmem, hcm, hlen, hout⟩

/-- Projected certificates describe the original CLIF interpreter result;
the availability map changes only the simulation relation. -/
theorem NativeProjectedRun.source_returns {Rd : BitVec 64 → Prop}
    {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {body : NativeCheckedBody f}
    {A : Nat → Nat → List Clif.ValueId} {bi entry : Nat} {s final : Clif.State}
    {vals shadow : List Clif.Val} {cm : Clif.Mem}
    (h : NativeProjectedRun body Rd env p A bi entry s vals shadow cm final) :
    ∃ fuel, Clif.runLoop env p fuel s = .returned vals cm := by
  induction h with
  | ret seg _ hd _ _ =>
    refine ⟨seg.block.body.length + 1, ?_⟩
    calc
      _ = Clif.runLoop env p (seg.block.body.length + 1) (seg.trace 0) :=
        congrArg (Clif.runLoop env p (seg.block.body.length + 1)) seg.starts.symm
      _ = _ := by rw [nativeRunLoop_prefix seg.steps, Clif.runLoop_succ, hd]
  | next seg hs _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨fuel, hfuel⟩ := ih
    refine ⟨seg.block.body.length + (fuel + 1), ?_⟩
    calc
      _ = Clif.runLoop env p (seg.block.body.length + (fuel + 1)) (seg.trace 0) :=
        congrArg (Clif.runLoop env p (seg.block.body.length + (fuel + 1))) seg.starts.symm
      _ = _ := by rw [nativeRunLoop_prefix seg.steps, Clif.runLoop_succ, hs]; exact hfuel

/-- The projected native run starts before the checked ABI setup, while the
source side starts at the original `runWith` entry. -/
theorem NativeProjectedRun.refines_entry {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} {body : NativeCheckedBody f} {A : Nat → Nat → List Clif.ValueId}
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hM : MemRefines F fn.slotBase syms base) (hFP : MemRefinesFP (fun _ => True) F fn.slotBase base)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (hdefs : nativeBodyDefsB body = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    {name : String} {args vals shadow : List Clif.Val} {cm cm' resultMem : Clif.Mem}
    {fr : Clif.Frame} {final : Clif.State} {dests : List Nat} {locs : List ArgLoc}
    {area : Nat} {pins : List (Reg × Reg)}
    (hfun : p.func? name = some f) (henter : Clif.enterFunc f args cm = .ok (fr, cm'))
    (hparam : ∀ b, f.entry? = some b → (b.params.map Prod.fst).Nodup ∧ nativeEntryDFGB body.ctx b = true)
    (hcheck : nativeEntryStaticB f body.ctx
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) body.vcode
      locs area dests pins = true)
    (hfixed : dests.all (fun d =>
      nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d) = true)
    (h : NativeProjectedRun body Rd env p A 0 (1 + (nativeStackSchedule dests locs args).length)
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
  have hheld : ValsHeld (Driver.restrict fr (A 0 0))
      (file ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) := by
    intro x v hv
    have hx : x ∈ A 0 0 := Driver.restrict_regs_isSome (fr := fr) (by rw [hv]; rfl)
    rw [Driver.restrict_regs_of_mem hx] at hv
    exact hh x v hv
  have hclosed : ∀ x ∈ A 0 0, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A 0 0 := by
    cases h with
    | ret seg _ _ _ _ => exact seg.closed 0 (Nat.zero_le _)
    | next seg _ _ _ _ _ _ _ _ _ _ _ => exact seg.closed 0 (Nat.zero_le _)
  obtain ⟨hnd, hparamB⟩ := hparam b hb
  have hdfg := nativeDFG_restrict (nativeEntryDFGB_sound hb henter hnd hparamB) hclosed
  obtain ⟨outs, w', hrun, hmem, hfree, hlen, hvals⟩ :=
    h.refines hbase hdsem hMR hctx hMRo hready hdefs hret file world hheld hdfg hw
  exact ⟨outs, w', hprefix.trans hrun, hmem, hfree, hlen, hvals⟩

end E2E
