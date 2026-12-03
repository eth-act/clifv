import FV.E2E.NativeReceiptEdge
import FV.Backend.Proof.LowerSpec
import FV.Backend.Proof.PrepareSound
import FV.Backend.Proof.RegallocFwd
import FV.Backend.Proof.RegallocOperands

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
      refine (htrace j hlt).projectDFG (fun _ hs => nativeBodyReadyB_sound hready hs (hr j hlt))
        hctx hdefs (hr j hlt) (ih (by omega)) ?_ (hflow j hlt)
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

/-- Validate statement transfer, register bounds, and closure through the terminator. -/
def nativeProjectedBlockB {f : Clif.Function} (body : NativeCheckedBody f)
    (bi : Nat) (b : Clif.Block) (A : Nat → List Clif.ValueId) : Bool :=
  (List.range (b.body.length + 1)).all (fun j => nativeProjectedClosedB body.ctx (A j)) &&
    (List.range b.body.length).all fun j =>
      match b.body[j]?, body.state.receipts[nativeBlockStart f bi + j]? with
      | some stmt, some r =>
        nativeProjectedFlowB stmt (A j) (A (j + 1)) &&
        (A j).all fun x =>
          decide (nativeResolvedNum body.state.alias (body.state.alias.size + 1) x < r.before.nextVreg)
      | _, _ => false

theorem nativeProjectedBlockB_closed {f : Clif.Function} {body : NativeCheckedBody f}
    {bi : Nat} {b : Clif.Block} {A : Nat → List Clif.ValueId}
    (h : nativeProjectedBlockB body bi b A = true) {j : Nat} (hj : j ≤ b.body.length) :
    nativeProjectedClosedB body.ctx (A j) = true := by
  simp only [nativeProjectedBlockB, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 j (List.mem_range.mpr (by omega))

theorem nativeProjectedBlockB_stmt {f : Clif.Function} {body : NativeCheckedBody f}
    {bi j : Nat} {b : Clif.Block} {A : Nat → List Clif.ValueId}
    {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (h : nativeProjectedBlockB body bi b A = true)
    (hs : b.body[j]? = some stmt) (hr : body.state.receipts[nativeBlockStart f bi + j]? = some r) :
    nativeProjectedFlowB stmt (A j) (A (j + 1)) = true ∧
    ∀ x ∈ A j, nativeResolvedNum body.state.alias (body.state.alias.size + 1) x < r.before.nextVreg := by
  simp only [nativeProjectedBlockB, Bool.and_eq_true, List.all_eq_true] at h
  have hj := h.2 j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  simpa only [hs, hr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using hj

/-- Must-availability is shared with the scalar lowering validator; native
checks below validate its claims against the native receipts and CFG. -/
def nativeProjectedAvailability {f : Clif.Function} (body : NativeCheckedBody f) :
    Nat → Nat → List Clif.ValueId :=
  Driver.availOf f (Driver.availIn f body.ctx)

def nativeProjectedTermB {f : Clif.Function} (body : NativeCheckedBody f)
    (A : Nat → Nat → List Clif.ValueId) (bi : Nat) (b : Clif.Block) : Bool :=
  let live := A bi b.body.length
  let edge := fun (call : Clif.BlockCall) =>
    match Driver.blockIdx? f call.block with
    | none => false
    | some ti =>
      match f.blocks[ti]? with
      | none => false
      | some target => nativeProjectedEdgeB body.ctx call target live (A ti 0)
  match b.term with
  | .ret xs => (xs ++ sretRet f).all live.contains
  | .jump call => edge call
  | .brif x yes no => live.contains x && edge yes && edge no
  | _ => false

/-- Check all source blocks, including unused blocks and both branch arms. -/
def nativeProjectedCFGB {f : Clif.Function} (body : NativeCheckedBody f)
    (A : Nat → Nat → List Clif.ValueId) : Bool :=
  (List.range f.blocks.length).all fun bi =>
    match f.blocks[bi]? with
    | none => false
    | some b =>
      decide (b.params.map Prod.fst).Nodup && nativeEntryDFGB body.ctx b &&
      nativeProjectedBlockB body bi b (A bi) && nativeProjectedTermB body A bi b

theorem nativeProjectedCFGB_block {f : Clif.Function} {body : NativeCheckedBody f}
    {A : Nat → Nat → List Clif.ValueId} {bi : Nat} {b : Clif.Block}
    (h : nativeProjectedCFGB body A = true) (hb : f.blocks[bi]? = some b) :
    (b.params.map Prod.fst).Nodup ∧ nativeEntryDFGB body.ctx b = true ∧
    nativeProjectedBlockB body bi b (A bi) = true ∧ nativeProjectedTermB body A bi b = true := by
  simp only [nativeProjectedCFGB, List.all_eq_true] at h
  have hc := h bi (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

theorem nativeProjectedTermB_edge {f : Clif.Function} {body : NativeCheckedBody f}
    {A : Nat → Nat → List Clif.ValueId} {bi : Nat} {b : Clif.Block} {fr : Clif.Frame}
    {call : Clif.BlockCall} (h : nativeProjectedTermB body A bi b = true)
    (ht : fr.term = b.term) (hs : NativeSourceEdge fr call) :
    ∃ ti target, Driver.blockIdx? f call.block = some ti ∧ f.blocks[ti]? = some target ∧
      nativeProjectedEdgeB body.ctx call target (A bi b.body.length) (A ti 0) = true := by
  have hc : (match Driver.blockIdx? f call.block with
    | none => false
    | some ti =>
      match f.blocks[ti]? with
      | none => false
      | some target => nativeProjectedEdgeB body.ctx call target (A bi b.body.length) (A ti 0)) = true := by
    rcases hs with hj | ⟨cond, yes, no, v, hterm, _, rfl⟩
    · simpa only [nativeProjectedTermB, ht.symm.trans hj] using h
    · simp only [nativeProjectedTermB, ht.symm.trans hterm, Bool.and_eq_true] at h
      by_cases hv : Clif.Sem.truthy v.bits = true
      · simpa only [hv, ite_true] using h.1.2
      · simpa only [hv, Bool.false_eq_true, ite_false] using h.2
  cases hi : Driver.blockIdx? f call.block with
  | none => simp [hi] at hc
  | some ti =>
    cases hb : f.blocks[ti]? with
    | none => simp [hi, hb] at hc
    | some target => exact ⟨ti, target, rfl, hb, by simpa only [hi, hb] using hc⟩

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
  checked : nativeProjectedBlockB body bi block (A bi) = true
  callers : s.callers = []

theorem NativeProjectedBlock.closed {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {A : Nat → Nat → List Clif.ValueId} {bi entry : Nat} {s : Clif.State}
    (seg : NativeProjectedBlock body Rd env p A bi entry s) (j : Nat) (hj : j ≤ seg.block.body.length) :
    ∀ x ∈ A bi j, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A bi j :=
  nativeProjectedClosedB_sound (nativeProjectedBlockB_closed seg.checked hj)

theorem NativeProjectedBlock.flow {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {A : Nat → Nat → List Clif.ValueId} {bi entry : Nat} {s : Clif.State}
    (seg : NativeProjectedBlock body Rd env p A bi entry s) (j : Nat) (hj : j < seg.block.body.length)
    (stmt : Clif.Stmt)
    (hs : (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt)) :
    (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A bi j) ∧
    (∀ x ∈ A bi (j + 1), x ∈ A bi j ∨ x ∈ stmt.results) ∧ (∀ x ∈ stmt.results, x ∉ A bi j) := by
  have hat : seg.block.body[j]? = some seg.block.body[j] := List.getElem?_eq_getElem hj
  have he : seg.block.body[j] = stmt :=
    congrArg Prod.snd (Option.some.inj ((nativeSourceAt seg.source hat).symm.trans hs))
  obtain ⟨r, hr, _⟩ := body.statement_at seg.source hj
  exact nativeProjectedFlowB_sound ((nativeProjectedBlockB_stmt seg.checked (he ▸ hat) hr).1)

theorem NativeProjectedBlock.bound {f : Clif.Function} {body : NativeCheckedBody f}
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {A : Nat → Nat → List Clif.ValueId} {bi entry : Nat} {s : Clif.State}
    (seg : NativeProjectedBlock body Rd env p A bi entry s) (j : Nat) (hj : j < seg.block.body.length)
    (r : LowerStmtReceipt) (hr : body.state.receipts[nativeBlockStart f bi + j]? = some r) :
    ∀ x ∈ A bi j, nativeResolvedNum body.state.alias (body.state.alias.size + 1) x < r.before.nextVreg :=
  (nativeProjectedBlockB_stmt seg.checked (List.getElem?_eq_getElem hj) hr).2

inductive NativeProjectedRun {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (env : Clif.Env) (p : Clif.Program) (A : Nat → Nat → List Clif.ValueId) :
    Nat → Nat → Clif.State → List Clif.Val → List Clif.Val → Clif.Mem → Clif.State → Prop
  | ret {bi entry s vals shadow cm xs} (seg : NativeProjectedBlock body Rd env p A bi entry s)
      (term : seg.block.term = .ret xs)
      (done : Clif.step env p (seg.trace seg.block.body.length) = .done vals cm)
      (hidden : (seg.trace seg.block.body.length).frame.getMany (sretRet f) = .ok shadow)
      (available : (xs ++ sretRet f).all (A bi seg.block.body.length).contains = true) :
      NativeProjectedRun body Rd env p A bi entry s vals shadow cm (seg.trace seg.block.body.length)
  | next {bi entry ti s t vals shadow cm final call target}
      (seg : NativeProjectedBlock body Rd env p A bi entry s)
      (step : Clif.step env p (seg.trace seg.block.body.length) = .next t)
      (selected : NativeSourceEdge (seg.trace seg.block.body.length).frame call)
      (dest : Driver.blockIdx? f call.block = some ti)
      (source : f.blocks[ti]? = some target) (distinct : (target.params.map Prod.fst).Nodup)
      (cond : (match seg.block.term with
        | .brif x _ _ => (A bi seg.block.body.length).contains x
        | _ => true) = true)
      (edge : nativeProjectedEdgeB body.ctx call target (A bi seg.block.body.length) (A ti 0) = true)
      (params : nativeEntryDFGB body.ctx target = true)
      (rest : NativeProjectedRun body Rd env p A ti 0 t vals shadow cm final) :
      NativeProjectedRun body Rd env p A bi entry s vals shadow cm final

/-- Segment a returning activation when every successful statement step
consumes exactly that statement. This does not require the step to be an
`evalInst`: an atomic environment call can also resume at the body tail. -/
theorem nativeRunLoop_block_of_tail {env : Clif.Env} {p : Clif.Program} {s : Clif.State}
    {stmts : List Clif.Stmt} {fuel : Nat} {vals : List Clif.Val} {cm : Clif.Mem}
    (hbody : s.frame.body = stmts)
    (htail : ∀ stmt ∈ stmts, ∀ {u : Clif.State} {rest : List Clif.Stmt} {n : Nat},
      u.frame.body = stmt :: rest → Clif.runLoop env p (n + 1) u = .returned vals cm →
      ∃ t, Clif.step env p u = .next t ∧ t.frame.body = rest ∧ t.frame.func = u.frame.func ∧
        t.frame.slots = u.frame.slots ∧ t.frame.term = u.frame.term ∧ t.callers = u.callers)
    (hrun : Clif.runLoop env p fuel s = .returned vals cm) :
    ∃ (trace : Nat → Clif.State) (remaining : Nat), trace 0 = s ∧
      fuel = stmts.length + remaining ∧
      (∀ j < stmts.length, Clif.step env p (trace j) = .next (trace (j + 1))) ∧
      (∀ j ≤ stmts.length, (trace j).frame.body = stmts.drop j ∧
        Clif.runLoop env p (stmts.length - j + remaining) (trace j) = .returned vals cm ∧
        (trace j).frame.func = s.frame.func ∧ (trace j).frame.slots = s.frame.slots ∧
        (trace j).frame.term = s.frame.term ∧ (trace j).callers = s.callers) ∧
      Clif.runLoop env p remaining (trace stmts.length) = .returned vals cm := by
  induction stmts generalizing s fuel with
  | nil =>
    refine ⟨fun _ => s, fuel, rfl, by simp, by simp, ?_, hrun⟩
    intro j hj
    have hj' : j = 0 := by simpa using hj
    subst j
    exact ⟨hbody, by simpa only [List.length_nil, Nat.zero_sub, Nat.zero_add] using hrun,
      rfl, rfl, rfl, rfl⟩
  | cons stmt rest ih =>
    cases fuel with
    | zero => simp at hrun
    | succ fuel =>
      have hwhole := hrun
      obtain ⟨t, he, hb, hfn, hslots, hterm, hstack⟩ := htail stmt List.mem_cons_self hbody hrun
      rw [Clif.runLoop_succ, he] at hrun
      obtain ⟨trace, remaining, hstart, hfuel, hsteps, hpoints, hrest⟩ :=
        ih (s := t) hb (fun st hm => htail st (List.mem_cons_of_mem _ hm)) hrun
      let all : Nat → Clif.State := fun | 0 => s | j + 1 => trace j
      have hsum : fuel + 1 = (stmt :: rest).length + remaining := by simp only [List.length_cons]; omega
      refine ⟨all, remaining, rfl, hsum, ?_, ?_, hrest⟩
      · intro j hj
        cases j with
        | zero => simpa only [all, hstart] using he
        | succ j => exact hsteps j (by simpa using hj)
      · intro j hj
        cases j with
        | zero =>
          exact ⟨hbody, by simpa only [Nat.sub_zero, ← hsum] using hwhole, rfl, rfl, rfl, rfl⟩
        | succ j =>
          obtain ⟨hbody', hrun', hfn', hslots', hterm', hstack'⟩ := hpoints j (by simpa using hj)
          exact ⟨hbody', by simpa only [List.length_cons, Nat.succ_sub_succ_eq_sub] using hrun',
            hfn'.trans hfn, hslots'.trans hslots, hterm'.trans hterm, hstack'.trans hstack⟩

private theorem nativeNonCall_step_tail {env : Clif.Env} {p : Clif.Program} {u : Clif.State}
    {stmt : Clif.Stmt} {rest : List Clif.Stmt} {n : Nat} {vals : List Clif.Val} {cm : Clif.Mem}
    (hb : u.frame.body = stmt :: rest) (hnon : nativeNonCallB stmt.inst = true)
    (hret : Clif.runLoop env p (n + 1) u = .returned vals cm) :
    ∃ t, Clif.step env p u = .next t ∧ t.frame.body = rest ∧ t.frame.func = u.frame.func ∧
      t.frame.slots = u.frame.slots ∧ t.frame.term = u.frame.term ∧ t.callers = u.callers := by
  have heq := Clif.step_inst env p u stmt rest hb
    (fun fn args he => by simp [he, nativeNonCallB] at hnon)
    (fun sig callee args he => by simp [he, nativeNonCallB] at hnon)
  rw [Clif.runLoop_succ, heq] at hret
  rw [heq]
  cases he : Clif.evalInst u.frame u.mem stmt.inst with
  | stuck msg => simp [he, Clif.StepResult.ofRes] at hret
  | trap c => simp [he, Clif.StepResult.ofRes] at hret
  | ok pair =>
    obtain ⟨vs, cm'⟩ := pair
    simp only [he, Clif.StepResult.ofRes_ok, Clif.continueWith] at hret ⊢
    cases hset : u.frame.regs.setMany stmt.results vs with
    | some regs => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | none => simp [hset] at hret

/-- Segment a successful interpreter run at the end of its non-call block
body. The resulting trace retains the original frames and memory. -/
theorem nativeRunLoop_block {env : Clif.Env} {p : Clif.Program} {s : Clif.State}
    {stmts : List Clif.Stmt} {fuel : Nat} {vals : List Clif.Val} {cm : Clif.Mem}
    (hbody : s.frame.body = stmts) (hnc : ∀ stmt ∈ stmts, nativeNonCallB stmt.inst = true)
    (hrun : Clif.runLoop env p fuel s = .returned vals cm) :
    ∃ (trace : Nat → Clif.State) (remaining : Nat), trace 0 = s ∧
      fuel = stmts.length + remaining ∧
      (∀ j < stmts.length, Clif.step env p (trace j) = .next (trace (j + 1))) ∧
      Clif.runLoop env p remaining (trace stmts.length) = .returned vals cm := by
  obtain ⟨trace, remaining, hstart, hfuel, hsteps, _, hrest⟩ := nativeRunLoop_block_of_tail hbody
    (fun stmt hm _ _ _ hb hret => nativeNonCall_step_tail hb (hnc stmt hm) hret) hrun
  exact ⟨trace, remaining, hstart, hfuel, hsteps, hrest⟩

/-- A direct call resolved by the per-function environment resumes at the
statement tail with exactly the environment's returned values and memory.
The returning-run premise rules out a mismatched result arity. -/
theorem nativeAtomicCall_tail {env : Clif.Env} {p : Clif.Program} {s : Clif.State}
    {fn : Clif.FnRef} {args results : List Clif.ValueId} {rest : List Clif.Stmt}
    {ext : Clif.ExtFunc} {inputs outputs vals : List Clif.Val} {mem cm : Clif.Mem}
    {fext : List Clif.Val → Clif.Mem → Clif.Outcome} {fuel : Nat}
    (hbody : s.frame.body = { results, inst := .call fn args } :: rest)
    (href : s.frame.func.extern? fn = some ext) (hargs : s.frame.getMany args = .ok inputs)
    (hty : inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params)
    (hlocal : p.func? ext.name = none) (henv : env.extern ext.name = some fext)
    (hout : fext inputs s.mem = .returned outputs mem)
    (hresult : outputs.map (·.ty) = Clif.AbiParam.tys ext.sig.returns)
    (hrun : Clif.runLoop env p (fuel + 1) s = .returned vals cm) :
    ∃ regs, s.frame.regs.setMany results outputs = some regs ∧
      Clif.step env p s = .next { s with frame := { s.frame with regs, body := rest }, mem } := by
  have hs : Clif.step env p s = Clif.continueWith s rest results outputs mem := by
    rw [Clif.step_call env p s rest results fn args hbody]
    simp [Clif.stepCall, Clif.Res.ofOption, href, hargs, Clif.checkTys, hty, hlocal, henv,
      hout, hresult, Clif.StepResult.ofRes_ok, Bind.bind, Pure.pure, Clif.Res.bind, Clif.Res.check]
  rw [Clif.runLoop_succ, hs, Clif.continueWith] at hrun
  cases hset : s.frame.regs.setMany results outputs with
  | none => simp [hset] at hrun
  | some regs => exact ⟨regs, rfl, by simp [hs, Clif.continueWith, hset]⟩

/-- Restrict the caller's register file without changing the arguments,
environment result, or continuation memory of an atomic direct call. -/
theorem nativeAtomicCall_project {env : Clif.Env} {p : Clif.Program} {s : Clif.State}
    {fn : Clif.FnRef} {args results A B : List Clif.ValueId} {rest : List Clif.Stmt}
    {ext : Clif.ExtFunc} {inputs outputs : List Clif.Val} {mem : Clif.Mem}
    {fext : List Clif.Val → Clif.Mem → Clif.Outcome} {full : Clif.Regs}
    (hbody : s.frame.body = { results, inst := .call fn args } :: rest)
    (href : s.frame.func.extern? fn = some ext) (hargs : s.frame.getMany args = .ok inputs)
    (hty : inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params)
    (hlocal : p.func? ext.name = none) (henv : env.extern ext.name = some fext)
    (hout : fext inputs s.mem = .returned outputs mem)
    (hresult : outputs.map (·.ty) = Clif.AbiParam.tys ext.sig.returns)
    (hfull : s.frame.regs.setMany results outputs = some full)
    (hlive : ∀ x ∈ args, x ∈ A) (hnd : results.Nodup)
    (hkeep : ∀ x ∈ B, x ∈ A ∨ x ∈ results) :
    let u := { s with frame := Driver.restrict s.frame A }
    ∃ tracked, instOutcome env p u.frame u.mem (.call fn args) = .ok (outputs, mem) ∧
      u.frame.regs.setMany results outputs = some tracked ∧ Clif.step env p u =
        .next { u with frame := { u.frame with regs := tracked, body := rest }, mem } ∧
      (Driver.restrict { s.frame with regs := tracked } B).regs =
        (Driver.restrict { s.frame with regs := full } B).regs := by
  intro u
  have hargs' : u.frame.getMany args = .ok inputs := by
    exact (Driver.getMany_congr (fun x hx => Driver.restrict_regs_of_mem (hlive x hx))).trans hargs
  obtain ⟨tracked, htracked⟩ := nativeSetMany_exists u.frame.regs (Driver.setMany_length hfull)
  have href' : u.frame.func.extern? fn = some ext := href
  have hout' : fext inputs u.mem = .returned outputs mem := hout
  refine ⟨tracked, ?_, htracked, ?_, nativeSetMany_restrict hfull htracked hnd hkeep⟩
  · simp [instOutcome, Clif.Res.ofOption, href', hargs', Clif.checkTys, hty, hlocal, henv,
      hout', hresult, Bind.bind, Pure.pure, Clif.Res.bind, Clif.Res.check]
  · rw [Clif.step_call env p u rest results fn args hbody]
    simp [Clif.stepCall, Clif.Res.ofOption, href', hargs', Clif.checkTys, hty, hlocal, henv,
      hout', hresult, Clif.StepResult.ofRes_ok, Bind.bind, Pure.pure, Clif.Res.bind, Clif.Res.check,
      Clif.continueWith, htracked]

/-- Simulate the finalized direct-call fragment against an atomic source
call and re-establish the projected caller continuation relation. -/
theorem NativeCheckedBody.projected_direct_call_step {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    (body : NativeCheckedBody f) (hdsem : Driver.DriverSem base)
    {i bi : Nat} {r : LowerStmtReceipt} {s : Clif.State} {A B args results : List Clif.ValueId}
    {fn : Clif.FnRef} {rest : List Clif.Stmt}
    {ext : Clif.ExtFunc} {inputs outputs : List Clif.Val} {mem : Clif.Mem}
    {fext : List Clif.Val → Clif.Mem → Clif.Outcome} {full : Clif.Regs}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, { results, inst := .call fn args }))
    (hr : body.state.receipts[i]? = some r)
    (hok : LowerInstOkR Rd (nativeQSem F Rd ctx base) MR env p body.ctx (.call fn args) results
      r.before r.results r.after r.after.emitted.toList)
    (hlo : body.state.alias.size ≤ r.before.nextVreg)
    (hbody : s.frame.body = { results, inst := .call fn args } :: rest)
    (href : s.frame.func.extern? fn = some ext) (hargs : s.frame.getMany args = .ok inputs)
    (hty : inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params)
    (hlocal : p.func? ext.name = none) (henv : env.extern ext.name = some fext)
    (hout : fext inputs s.mem = .returned outputs mem)
    (hresult : outputs.map (·.ty) = Clif.AbiParam.tys ext.sig.returns)
    (hfull : s.frame.regs.setMany results outputs = some full)
    (hlive : ∀ x ∈ args, x ∈ A) (hnd : results.Nodup)
    (hkeep : ∀ x ∈ B, x ∈ A ∨ x ∈ results)
    (hctx : nativeQCtxCheck f body.ctx = true) (hdefs : nativeBodyDefsB body = true)
    (hfresh : ∀ x ∈ results, x ∉ A)
    (hclosed : ∀ S ∈ [A, B], ∀ x ∈ S, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ S)
    (hfunc : s.frame.func = body.ctx.func) (hd : DFGCons body.ctx (Driver.restrict s.frame A))
    (hread : InitIn Rd s.mem) {ρ : Nat → CV} {w : Arm.ArmState} (hm : MR s.frame.slots s.mem w) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    ValsHeld (Driver.restrict s.frame A) (ρ ∘ gn) →
    (∀ x ∈ A, ¬ (r.before.nextVreg ≤ gn x ∧ gn x < r.after.nextVreg)) →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd ctx base)) (.run ⟨bi, r.offset, ρ, w⟩)
      (.run ⟨bi, r.offset + r.after.emitted.size, ρ', w'⟩) ∧
      ValsHeld (Driver.restrict { s.frame with regs := full, body := rest } B) (ρ' ∘ gn) ∧
      MR s.frame.slots mem w' ∧
      DFGCons body.ctx (Driver.restrict { s.frame with regs := full, body := rest } B) := by
  intro gn hheld hno
  obtain ⟨tracked, hio, hset, _, hregs⟩ :=
    nativeAtomicCall_project (B := B) hbody href hargs hty hlocal henv hout hresult hfull hlive hnd hkeep
  obtain ⟨file, world, hstar, hvals, hmem⟩ :=
    body.stmt_step_of_contract hdsem hs hr hok hlo
      (fr := Driver.restrict s.frame A) (fr' := { s.frame with regs := tracked })
      hfunc hd hm hread hio hset hnd rfl hheld
      (fun x hx => hno x (Driver.restrict_regs_isSome hx))
  have hnext := body.direct_call_dfg_after (fr := Driver.restrict s.frame A)
    hs hr hctx hdefs hfunc href hresult hd hset hnd
    (fun x d info cl v _ hv hd' hi hc hp y hy hw => by
      have hx : x ∈ A := Driver.restrict_regs_isSome (fr := s.frame) (by rw [hv]; rfl)
      exact hfresh y hw (hclosed A (by simp) x hx d info cl hd' hi hc hp y hy))
  have hproj : DFGCons body.ctx (Driver.restrict { s.frame with regs := tracked } B) :=
    nativeDFG_restrict hnext (hclosed B (by simp))
  refine ⟨file, world, hstar, ?_, hmem, ?_⟩
  · intro x v hv
    have hv' : (Driver.restrict { s.frame with regs := tracked } B).regs x = some v := by
      rw [hregs]
      exact hv
    have hx : x ∈ B := Driver.restrict_regs_isSome (fr := { s.frame with regs := tracked })
      (by rw [hv']; rfl)
    rw [Driver.restrict_regs_of_mem hx] at hv'
    exact hvals x v hv'
  · refine ⟨?_, ?_⟩
    · intro x d info cl v hx hi hc hp hv
      have hv' : (Driver.restrict { s.frame with regs := tracked } B).regs x = some v := by
        rw [hregs]
        exact hv
      obtain ⟨vs, he, hval⟩ := hproj.1 x d info cl v hx hi hc hp hv'
      refine ⟨vs, fun cm => ?_, hval⟩
      refine (Driver.evalInst_congr
        (fr := Driver.restrict { s.frame with regs := tracked } B)
        (fr' := Driver.restrict { s.frame with regs := full, body := rest } B)
        rfl rfl cm cl (fun y _ => ?_)).trans (he cm)
      exact (congrFun hregs y).symm
    · intro x ty v hx hv
      apply hproj.2 x ty v hx
      rw [hregs]
      exact hv

/-- Source and lowering evidence for one returning direct-call continuation. -/
def NativeMixedCallStep {f : Clif.Function} (body : NativeCheckedBody f)
    (Rd : BitVec 64 → Prop) (sem : Sem) (MR : MemRelT) (env : Clif.Env) (p : Clif.Program)
    (i bi : Nat) (r : LowerStmtReceipt) (s t : Clif.State) : Prop :=
  ∃ (fn : Clif.FnRef) (args results : List Clif.ValueId) (rest : List Clif.Stmt)
    (ext : Clif.ExtFunc) (inputs outputs : List Clif.Val) (mem : Clif.Mem)
    (callee : List Clif.Val → Clif.Mem → Clif.Outcome) (full : Clif.Regs),
    (Driver.nativeSourceStmts f)[i]? = some (bi, { results, inst := .call fn args }) ∧
    s.frame.body = { results, inst := .call fn args } :: rest ∧
    s.frame.func.extern? fn = some ext ∧ s.frame.getMany args = .ok inputs ∧
    inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params ∧
    p.func? ext.name = none ∧ env.extern ext.name = some callee ∧
    callee inputs s.mem = .returned outputs mem ∧
    outputs.map (·.ty) = Clif.AbiParam.tys ext.sig.returns ∧
    s.frame.regs.setMany results outputs = some full ∧
    t = { s with frame := { s.frame with regs := full, body := rest }, mem } ∧
    results.Nodup ∧ body.state.alias.size ≤ r.before.nextVreg ∧
    LowerInstOkR Rd sem MR env p body.ctx (.call fn args) results
      r.before r.results r.after r.after.emitted.toList

/-- Compose mixed statements at checked offsets, preserving projected DFG,
value and memory relations at every boundary. -/
theorem NativeCheckedBody.projected_mixed_sequence {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F ctx.slotBase syms f MR)
    (hdefs : nativeBodyDefsB body = true)
    {bi start n entry : Nat} {r : Nat → LowerStmtReceipt} {s : Nat → Clif.State} {A : Nat → List Clif.ValueId}
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi) (hentry : 0 < n → (r 0).offset = entry)
    (htrace : ∀ j < n, NativeTraceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hflow : ∀ j < n, ∀ stmt, (Driver.nativeSourceStmts f)[start + j]? = some (bi, stmt) →
      (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A j) ∧
      (∀ x ∈ A (j + 1), x ∈ A j ∨ x ∈ stmt.results) ∧ (∀ x ∈ stmt.results, x ∉ A j))
    (hclosed : ∀ j ≤ n, ∀ x ∈ A j, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A j)
    (hcases : ∀ j < n,
      (∀ stmt, (Driver.nativeSourceStmts f)[start + j]? = some (bi, stmt) →
        nativeStatementReadyB body stmt (r j) = true) ∨
      NativeMixedCallStep body Rd (nativeQSem F Rd ctx base) MR env p
        (start + j) bi (r j) (s j) (s (j + 1)))
    (ρ : Nat → CV) (w : Arm.ArmState) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    (∀ j < n, ∀ x ∈ A j, ¬ ((r j).before.nextVreg ≤ gn x ∧ gn x < (r j).after.nextVreg)) →
    ValsHeld (Driver.restrict (s 0).frame (A 0)) (ρ ∘ gn) →
    MR (s 0).frame.slots (s 0).mem w → DFGCons body.ctx (Driver.restrict (s 0).frame (A 0)) →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd ctx base)) (.run ⟨bi, entry, ρ, w⟩)
      (.run ⟨bi, if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size, ρ', w'⟩) ∧
      ValsHeld (Driver.restrict (s n).frame (A n)) (ρ' ∘ gn) ∧ MR (s n).frame.slots (s n).mem w' ∧
      DFGCons body.ctx (Driver.restrict (s n).frame (A n)) := by
  intro gn hno hheld hm hd
  refine body.stmt_sequence bi start n entry
    (fun j => { s j with frame := Driver.restrict (s j).frame (A j) }) r hr hblock hentry
    (fun st file world => ValsHeld st.frame (file ∘ gn) ∧ MR st.frame.slots st.mem world ∧
      DFGCons body.ctx st.frame) ?_ ρ w ⟨hheld, hm, hd⟩
  intro j hj file world ⟨held, hmem, hdfg⟩
  have hclose : ∀ S ∈ [A j, A (j + 1)], ∀ x ∈ S, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ S := by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact hclosed j (by omega)
    · exact hclosed (j + 1) (by omega)
  rcases hcases j hj with hready | ⟨fn, args, results, rest, ext, ins, outs, mem, callee, full,
      hs, hbody, href, hargs, hty, hlocal, henv, hout, hresult, hfull, ht, hnd, hlo, hok⟩
  · obtain ⟨file', world', hrun, hv, hm⟩ :=
      body.projected_stmt_step hbase hdsem hMR hctx hMRo (htrace j hj) hready (hr j hj)
        (fun stmt hs => ⟨(hflow j hj stmt hs).1, (hflow j hj stmt hs).2.1⟩)
        hdfg hmem held (hno j hj)
    exact ⟨file', world', hrun, hv, hm,
      (htrace j hj).projectDFG hready hctx hdefs (hr j hj) hdfg hclose (hflow j hj)⟩
  · obtain ⟨hlive, hkeep, hfresh⟩ := hflow j hj _ hs
    rw [ht]
    exact body.projected_direct_call_step hdsem hs (hr j hj) hok hlo hbody href hargs hty hlocal
      henv hout hresult hfull hlive hnd hkeep hctx hdefs hfresh hclose
      (htrace j hj).func hdfg (htrace j hj).readable hmem held (hno j hj)

/-- Run the checked mixed statement prefix to the actual terminator offset. -/
theorem NativeCheckedBody.projected_mixed_prefix {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F ctx.slotBase syms f MR)
    (hdefs : nativeBodyDefsB body = true)
    {bi entry : Nat} {b : Clif.Block} {vb : VBlock}
    {r : Nat → LowerStmtReceipt} {s : Nat → Clif.State} {A : Nat → List Clif.ValueId}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hlayout : nativeBlockLayoutB body bi (nativeBlockStart f bi) entry = true)
    (hr : ∀ j < b.body.length, body.state.receipts[nativeBlockStart f bi + j]? = some (r j))
    (htrace : ∀ j < b.body.length, NativeTraceStep body Rd env p
      (nativeBlockStart f bi + j) bi (r j) (s j) (s (j + 1)))
    (hflow : ∀ j < b.body.length, ∀ stmt,
      (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) →
      (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A j) ∧
      (∀ x ∈ A (j + 1), x ∈ A j ∨ x ∈ stmt.results) ∧ (∀ x ∈ stmt.results, x ∉ A j))
    (hclosed : ∀ j ≤ b.body.length, ∀ x ∈ A j, ∀ d info cl,
      body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A j)
    (hcases : ∀ j < b.body.length,
      (∀ stmt, (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) →
        nativeStatementReadyB body stmt (r j) = true) ∨
      NativeMixedCallStep body Rd (nativeQSem F Rd ctx base) MR env p
        (nativeBlockStart f bi + j) bi (r j) (s j) (s (j + 1)))
    (ρ : Nat → CV) (w : Arm.ArmState) :
    let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
    let n := b.body.length
    (∀ j < n, ∀ x ∈ A j, ¬ ((r j).before.nextVreg ≤ gn x ∧ gn x < (r j).after.nextVreg)) →
    ValsHeld (Driver.restrict (s 0).frame (A 0)) (ρ ∘ gn) →
    MR (s 0).frame.slots (s 0).mem w → DFGCons body.ctx (Driver.restrict (s 0).frame (A 0)) →
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd ctx base)) (.run ⟨bi, entry, ρ, w⟩)
      (.run ⟨bi, vb.insts.size - 1, ρ', w'⟩) ∧
      ValsHeld (Driver.restrict (s n).frame (A n)) (ρ' ∘ gn) ∧ MR (s n).frame.slots (s n).mem w' ∧
      DFGCons body.ctx (Driver.restrict (s n).frame (A n)) := by
  intro gn n hno hheld hm hd
  obtain ⟨hblock, hentry, hstop⟩ := nativeBlockLayoutB_offsets hb hv hlayout hr
  rw [← hstop]
  exact body.projected_mixed_sequence hbase hdsem hMR hctx hMRo hdefs hr hblock hentry
    htrace hflow hclosed hcases ρ w hno hheld hm hd

/-- Recover the source arguments, results and memory of a successful atomic
direct call, together with the exact caller continuation. -/
theorem nativeAtomicDirectCall_result {env : Clif.Env} {p : Clif.Program} {s : Clif.State}
    {fn : Clif.FnRef} {args results : List Clif.ValueId} {rest : List Clif.Stmt}
    {vals : List Clif.Val} {cm : Clif.Mem} {fuel : Nat}
    (hbody : s.frame.body = { results, inst := .call fn args } :: rest)
    (hlocal : ∀ ext, s.frame.func.extern? fn = some ext → p.func? ext.name = none)
    (hrun : Clif.runLoop env p (fuel + 1) s = .returned vals cm) :
    ∃ ext fext inputs outputs mem regs,
      s.frame.func.extern? fn = some ext ∧ s.frame.getMany args = .ok inputs ∧
      inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params ∧
      env.extern ext.name = some fext ∧ fext inputs s.mem = .returned outputs mem ∧
      outputs.map (·.ty) = Clif.AbiParam.tys ext.sig.returns ∧
      s.frame.regs.setMany results outputs = some regs ∧
      Clif.step env p s = .next { s with frame := { s.frame with regs, body := rest }, mem } := by
  have hs := Clif.step_call env p s rest results fn args hbody
  rw [Clif.runLoop_succ, hs] at hrun
  rw [hs]
  cases href : s.frame.func.extern? fn with
  | none => simp [Clif.stepCall, Clif.Res.ofOption, href, Bind.bind, Clif.Res.bind,
      Clif.StepResult.ofRes] at hrun
  | some ext =>
    cases hargs : s.frame.getMany args with
    | stuck msg => simp [Clif.stepCall, Clif.Res.ofOption, href, hargs, Bind.bind,
        Clif.Res.bind, Clif.StepResult.ofRes] at hrun
    | trap c => simp [Clif.stepCall, Clif.Res.ofOption, href, hargs, Bind.bind,
        Clif.Res.bind, Clif.StepResult.ofRes] at hrun
    | ok inputs =>
      by_cases hty : inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params
      · cases henv : env.extern ext.name with
        | none => simp [Clif.stepCall, Clif.Res.ofOption, href, hargs, Clif.checkTys,
            Clif.Res.check, Clif.Res.bind, Bind.bind, Pure.pure, hty, hlocal ext href,
            henv, Clif.StepResult.ofRes] at hrun
        | some fext =>
          have hlocal' := hlocal ext href
          simp only [Clif.stepCall, Clif.Res.ofOption, href, hargs, Clif.checkTys,
            Clif.Res.check, Clif.Res.bind, Bind.bind, Pure.pure, hty, beq_self_eq_true, ite_true,
            Clif.StepResult.ofRes, hlocal', henv] at hrun ⊢
          cases hout : fext inputs s.mem with
          | outOfFuel => simp [hout] at hrun
          | trapped c => simp [hout] at hrun
          | stuck msg => simp [hout] at hrun
          | returned outputs mem =>
            by_cases hresult : outputs.map (·.ty) = Clif.AbiParam.tys ext.sig.returns
            · simp only [hout, hresult, beq_self_eq_true, ite_true, Clif.continueWith] at hrun ⊢
              cases hset : s.frame.regs.setMany results outputs with
              | none => simp [hset] at hrun
              | some regs => exact ⟨ext, fext, inputs, outputs, mem, regs,
                  rfl, rfl, hty, henv, hout, hresult, hset, rfl⟩
            · simp [hout, hresult] at hrun
      · simp [Clif.stepCall, Clif.Res.ofOption, href, hargs, Clif.checkTys, hty,
          Clif.Res.check, Clif.Res.bind, Bind.bind, Clif.StepResult.ofRes] at hrun

/-- A successful environment-resolved direct call resumes its caller. -/
theorem nativeAtomicDirectCall_step {env : Clif.Env} {p : Clif.Program} {s : Clif.State}
    {fn : Clif.FnRef} {args results : List Clif.ValueId} {rest : List Clif.Stmt}
    {vals : List Clif.Val} {cm : Clif.Mem} {fuel : Nat}
    (hbody : s.frame.body = { results, inst := .call fn args } :: rest)
    (hlocal : ∀ ext, s.frame.func.extern? fn = some ext → p.func? ext.name = none)
    (hrun : Clif.runLoop env p (fuel + 1) s = .returned vals cm) :
    ∃ t, Clif.step env p s = .next t ∧
      t.frame.body = rest ∧ t.frame.func = s.frame.func ∧ t.frame.slots = s.frame.slots ∧
      t.frame.term = s.frame.term ∧ t.callers = s.callers := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hs⟩ :=
    nativeAtomicDirectCall_result hbody hlocal hrun
  exact ⟨_, hs, rfl, rfl, rfl, rfl, rfl⟩

/-- Segment the body of a returning atomic activation, including ordinary
direct calls resolved through the environment. The block terminator is
left unexecuted, as in the non-call trace. -/
theorem nativeRunLoop_block_atomicDirect {env : Clif.Env} {p : Clif.Program} {s : Clif.State}
    {stmts : List Clif.Stmt} {fuel : Nat} {vals : List Clif.Val} {cm : Clif.Mem}
    (hbody : s.frame.body = stmts)
    (hforms : ∀ stmt ∈ stmts, nativeNonCallB stmt.inst = true ∨ ∃ fn args, stmt.inst = .call fn args)
    (hlocal : ∀ name, p.func? name = none)
    (hrun : Clif.runLoop env p fuel s = .returned vals cm) :
    ∃ (trace : Nat → Clif.State) (remaining : Nat), trace 0 = s ∧
      fuel = stmts.length + remaining ∧
      (∀ j < stmts.length, Clif.step env p (trace j) = .next (trace (j + 1))) ∧
      (∀ j ≤ stmts.length, (trace j).frame.body = stmts.drop j ∧
        Clif.runLoop env p (stmts.length - j + remaining) (trace j) = .returned vals cm ∧
        (trace j).frame.func = s.frame.func ∧ (trace j).frame.slots = s.frame.slots ∧
        (trace j).frame.term = s.frame.term ∧ (trace j).callers = s.callers) ∧
      Clif.runLoop env p remaining (trace stmts.length) = .returned vals cm := by
  refine nativeRunLoop_block_of_tail hbody ?_ hrun
  rintro ⟨results, inst⟩ hm u rest n hb hr
  rcases hforms ⟨results, inst⟩ hm with hnc | ⟨fn, args, he⟩
  · exact nativeNonCall_step_tail hb hnc hr
  · change inst = .call fn args at he
    subst inst
    exact nativeAtomicDirectCall_step hb (fun ext _ => hlocal ext.name) hr

/-- Every original statement in a checked block takes the interpreter's
non-call path. This is obtained from the actual indexed receipt. -/
theorem NativeCheckedBody.block_noncall {f : Clif.Function} (body : NativeCheckedBody f)
    {bi : Nat} {b : Clif.Block} (hb : f.blocks[bi]? = some b)
    (hready : nativeBodyReadyB body = true) :
    ∀ stmt ∈ b.body, nativeNonCallB stmt.inst = true := by
  intro stmt hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨r, hr, _⟩ := body.statement_at hb (List.getElem?_eq_some_iff.mp hj).1
  exact (nativeStatementReadyB_sound (nativeBodyReadyB_sound hready (nativeSourceAt hb hj) hr)).2.2.2.1

/-- The initial block follows the ABI setup; later blocks start at zero. -/
def nativeProjectedLayoutB {f : Clif.Function} (body : NativeCheckedBody f) (entry : Nat) : Bool :=
  (List.range f.blocks.length).all fun bi =>
    nativeBlockLayoutB body bi (nativeBlockStart f bi) (if bi = 0 then entry else 0) &&
      nativeBlockTermB body bi

theorem nativeProjectedLayoutB_block {f : Clif.Function} {body : NativeCheckedBody f}
    {entry bi : Nat} {b : Clif.Block}
    (h : nativeProjectedLayoutB body entry = true) (hb : f.blocks[bi]? = some b) :
    nativeBlockLayoutB body bi (nativeBlockStart f bi) (if bi = 0 then entry else 0) = true ∧
      nativeBlockTermB body bi = true := by
  simp only [nativeProjectedLayoutB, List.all_eq_true, Bool.and_eq_true] at h
  exact h bi (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)

/-- Invert one returning block terminator in the original interpreter.
Internal calls and all non-returning outcomes are outside this receipt scope. -/
theorem NativeCheckedBody.returning_terminator {f : Clif.Function} (body : NativeCheckedBody f)
    {env : Clif.Env} {p : Clif.Program} {s : Clif.State} {bi fuel : Nat} {b : Clif.Block}
    {vals : List Clif.Val} {cm : Clif.Mem}
    (hb : f.blocks[bi]? = some b) (hc : nativeBlockTermB body bi = true)
    (he : s.frame.body = []) (ht : s.frame.term = b.term) (hstack : s.callers = [])
    (hrun : Clif.runLoop env p (fuel + 1) s = .returned vals cm) :
    (∃ xs, b.term = .ret xs ∧ Clif.step env p s = .done vals cm) ∨
    ∃ call t, NativeSourceEdge s.frame call ∧ Clif.step env p s = .next t ∧
      Clif.runLoop env p fuel t = .returned vals cm := by
  have edge : ∀ call, NativeSourceEdge s.frame call →
      ∃ t, Clif.step env p s = .next t ∧ Clif.runLoop env p fuel t = .returned vals cm := by
    intro call hsel
    have hs : Clif.step env p s =
        Clif.StepResult.ofRes (Clif.enterBlock s.frame call) (fun fr => .next {s with frame := fr}) := by
      rcases hsel with hj | ⟨x, yes, no, v, hterm, hval, rfl⟩
      · simp only [Clif.step, he, hj, Clif.stepTerm]
      · simp only [Clif.step, he, hterm, Clif.stepTerm, hval, Clif.StepResult.ofRes_ok]
    rw [Clif.runLoop_succ, hs] at hrun
    cases henter : Clif.enterBlock s.frame call with
    | stuck msg => simp [henter, Clif.StepResult.ofRes] at hrun
    | trap code => simp [henter, Clif.StepResult.ofRes] at hrun
    | ok fr =>
      exact ⟨{ s with frame := fr }, by rw [hs, henter, Clif.StepResult.ofRes_ok],
        by simpa only [henter, Clif.StepResult.ofRes_ok] using hrun⟩
  cases hbterm : b.term with
  | ret xs =>
    refine Or.inl ⟨xs, rfl, ?_⟩
    have hn : ∀ t, Clif.step env p s ≠ .next t := by
      intro t hn
      exact (Driver.stepTerm_ret hstack).1 t (by simpa only [Clif.step, he, ht, hbterm] using hn)
    rw [Clif.runLoop_succ] at hrun
    cases hs : Clif.step env p s with
    | next t => exact (hn t hs).elim
    | done vs m => simpa only [hs, Clif.Outcome.returned.injEq, Clif.StepResult.done.injEq] using hrun
    | trapped code => simp [hs] at hrun
    | stuck msg => simp [hs] at hrun
  | jump call =>
    have hsel : NativeSourceEdge s.frame call := Or.inl (ht.trans hbterm)
    obtain ⟨t, hs, hr⟩ := edge call hsel
    exact Or.inr ⟨call, t, hsel, hs, hr⟩
  | brif x yes no =>
    have hterm := ht.trans hbterm
    cases hx : s.frame.get x with
    | trap code => simp [Clif.runLoop_succ, Clif.step, he, hterm, Clif.stepTerm, hx, Clif.StepResult.ofRes] at hrun
    | stuck msg => simp [Clif.runLoop_succ, Clif.step, he, hterm, Clif.stepTerm, hx, Clif.StepResult.ofRes] at hrun
    | ok v =>
      let call := if Clif.Sem.truthy v.bits then yes else no
      have hsel : NativeSourceEdge s.frame call := Or.inr ⟨x, yes, no, v, hterm, hx, rfl⟩
      obtain ⟨t, hs, hr⟩ := edge call hsel
      exact Or.inr ⟨call, t, hsel, hs, hr⟩
  | _ => simp [nativeBlockTermB, hb, hbterm] at hc

/-- Construct a projected branch certificate from the whole-function check
and the actual source successor. -/
theorem NativeProjectedRun.checkedNext {Rd : BitVec 64 → Prop}
    {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {body : NativeCheckedBody f}
    {A : Nat → Nat → List Clif.ValueId} {bi entry ti : Nat} {s t final : Clif.State}
    {vals shadow : List Clif.Val} {cm : Clif.Mem} {call : Clif.BlockCall}
    (cfg : nativeProjectedCFGB body A = true)
    (seg : NativeProjectedBlock body Rd env p A bi entry s)
    (ht : (seg.trace seg.block.body.length).frame.term = seg.block.term)
    (step : Clif.step env p (seg.trace seg.block.body.length) = .next t)
    (sel : NativeSourceEdge (seg.trace seg.block.body.length).frame call)
    (dest : Driver.blockIdx? f call.block = some ti)
    (rest : NativeProjectedRun body Rd env p A ti 0 t vals shadow cm final) :
    NativeProjectedRun body Rd env p A bi entry s vals shadow cm final := by
  have hc := (nativeProjectedCFGB_block cfg seg.source).2.2.2
  obtain ⟨idx, target, hi, hb, he⟩ := nativeProjectedTermB_edge hc ht sel
  have heq := Option.some.inj (hi.symm.trans dest)
  subst idx
  obtain ⟨hnd, hp, _, _⟩ := nativeProjectedCFGB_block cfg hb
  have hcond : (match seg.block.term with
    | .brif x _ _ => (A bi seg.block.body.length).contains x
    | _ => true) = true := by
    cases hterm : seg.block.term with
    | brif x yes no =>
      simp only [nativeProjectedTermB, hterm, Bool.and_eq_true] at hc
      exact hc.1.1
    | _ => rfl
  exact .next seg step sel dest hb hnd hcond he hp rest

/-- The function check covers both explicit and hidden return operands. -/
theorem NativeProjectedRun.checkedRet {Rd : BitVec 64 → Prop}
    {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {body : NativeCheckedBody f}
    {A : Nat → Nat → List Clif.ValueId} {bi entry : Nat} {s : Clif.State}
    {vals shadow : List Clif.Val} {cm : Clif.Mem} {xs : List Nat}
    (cfg : nativeProjectedCFGB body A = true)
    (seg : NativeProjectedBlock body Rd env p A bi entry s)
    (ht : seg.block.term = .ret xs)
    (step : Clif.step env p (seg.trace seg.block.body.length) = .done vals cm)
    (hidden : (seg.trace seg.block.body.length).frame.getMany (sretRet f) = .ok shadow) :
    NativeProjectedRun body Rd env p A bi entry s vals shadow cm (seg.trace seg.block.body.length) :=
  .ret seg ht step hidden (by
    simpa only [nativeProjectedTermB, ht] using (nativeProjectedCFGB_block cfg seg.source).2.2.2)

/-- Construct the native certificate directly from a successful CLIF run.
Readability and hidden returns are required only at reachable source states. -/
theorem NativeCheckedBody.projected_of_run {f : Clif.Function} (body : NativeCheckedBody f)
    {Rd : BitVec 64 → Prop} {env : Clif.Env} {p : Clif.Program}
    {A : Nat → Nat → List Clif.ValueId} {entry : Nat} {root : Clif.State}
    (hctx : nativeQCtxCheck f body.ctx = true) (hready : nativeBodyReadyB body = true)
    (hcfg : nativeProjectedCFGB body A = true) (hlayout : nativeProjectedLayoutB body entry = true)
    (hnoEntry : ∀ b ∈ f.blocks, ∀ id ∈ Driver.succIds b.term, Driver.blockIdx? f id ≠ some 0)
    (hread : ∀ u, Star (fun s t => Clif.step env p s = .next t) root u → InitIn Rd u.mem)
    (hhidden : ∀ u, Star (fun s t => Clif.step env p s = .next t) root u →
      ∀ vals cm, Clif.step env p u = .done vals cm → ∃ shadow, u.frame.getMany (sretRet f) = .ok shadow)
    {fuel bi : Nat} {s : Clif.State} {b : Clif.Block} {vals : List Clif.Val} {cm : Clif.Mem}
    (hb : f.blocks[bi]? = some b) (hbody : s.frame.body = b.body)
    (hf : s.frame.func = f) (ht : s.frame.term = b.term) (hcall : s.callers = [])
    (hreach : Star (fun s t => Clif.step env p s = .next t) root s)
    (hrun : Clif.runLoop env p fuel s = .returned vals cm) :
    ∃ shadow final, NativeProjectedRun body Rd env p A bi (if bi = 0 then entry else 0)
      s vals shadow cm final := by
  induction fuel using Nat.strongRecOn generalizing bi s b with
  | ind fuel ih =>
    obtain ⟨trace, remaining, hstart, hlen, hsteps, htail⟩ :=
      nativeRunLoop_block hbody (body.block_noncall hb hready) hrun
    have reachable : ∀ j ≤ b.body.length, Star (fun s t => Clif.step env p s = .next t) root (trace j) := by
      intro j
      induction j with
      | zero => intro _; rw [hstart]; exact hreach
      | succ j ihj =>
        intro hj
        exact (ihj (by omega)).trans (Star.single (hsteps j (by omega)))
    have hrd : ∀ j < b.body.length,
        (trace j).mem.allocs = (trace 0).mem.allocs → InitIn Rd (trace j).mem :=
      fun j hj _ => hread _ (reachable j (by omega))
    obtain ⟨_, _, _, he, hfunc, hterm, hstack⟩ := body.trace_shape hb hready
      (by simpa only [hstart] using hbody)
      (by simpa only [hstart] using hf.trans (nativeQCtxCheck_sound hctx).func.symm) hsteps hrd
    rw [hstart] at hfunc hterm hstack
    have hf' := hfunc.trans hf
    have ht' := hterm.trans ht
    have hc' := hstack.trans hcall
    obtain ⟨hl, htermB⟩ := nativeProjectedLayoutB_block hlayout hb
    obtain ⟨vb, hv⟩ : ∃ vb, body.vcode.blocks[bi]? = some vb := by
      cases hv : body.vcode.blocks[bi]? with
      | none => simp [nativeBlockLayoutB, hb, hv] at hl
      | some vb => exact ⟨vb, rfl⟩
    let seg : NativeProjectedBlock body Rd env p A bi (if bi = 0 then entry else 0) s :=
      ⟨b, vb, trace, hstart, hb, hv, hl, htermB, hbody, hf, ht, hsteps,
        fun j hj _ => hread _ (reachable j (by omega)), (nativeProjectedCFGB_block hcfg hb).2.2.1, hcall⟩
    cases remaining with
    | zero => simp at htail
    | succ n =>
      rcases body.returning_terminator hb htermB he ht' hc' htail with ⟨xs, hret, hdone⟩ |
          ⟨call, t, hsel, hs, hrest⟩
      · obtain ⟨shadow, hshadow⟩ := hhidden _ (reachable _ (Nat.le_refl _)) _ _ hdone
        exact ⟨shadow, _, NativeProjectedRun.checkedRet hcfg seg hret hdone hshadow⟩
      · obtain ⟨ti, target, hi, htarget, _⟩ :=
          nativeProjectedTermB_edge (nativeProjectedCFGB_block hcfg hb).2.2.2 ht' hsel
        have hbt : call.block ∈ Driver.succIds b.term := by
          rcases hsel with hj | ⟨x, yes, no, v, hh, _, rfl⟩
          · simp [Driver.succIds, Driver.dests, ht'.symm.trans hj]
          · rw [ht'.symm.trans hh]
            split <;> simp [Driver.succIds, Driver.dests]
        have hn : ti ≠ 0 := fun hz =>
          hnoEntry b (List.mem_iff_getElem?.mpr ⟨bi, hb⟩) call.block hbt (hz ▸ hi)
        obtain ⟨henter, hcaller, _⟩ := nativeEdge_source he hsel hs
        have hb' := hf' ▸ nativeBlock_lookup hi htarget
        obtain ⟨tb, args, regs, htb, _, _, _, hfr⟩ := Driver.enterBlock_spec henter
        rw [hb'] at htb
        cases htb
        obtain ⟨shadow, final, hcert⟩ := ih n (by omega) htarget
          (by rw [hfr]) (by rw [hfr]; exact hf') (by rw [hfr]) (hcaller.trans hc')
          ((reachable _ (Nat.le_refl _)).trans (Star.single hs)) hrest
        exact ⟨shadow, final, NativeProjectedRun.checkedNext hcfg seg ht' hs hsel hi
          (by simpa only [hn, ite_false] using hcert)⟩

theorem NativeProjectedRun.entryClosedB {Rd : BitVec 64 → Prop}
    {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {body : NativeCheckedBody f}
    {A : Nat → Nat → List Clif.ValueId} {bi entry : Nat} {s final : Clif.State}
    {vals shadow : List Clif.Val} {cm : Clif.Mem}
    (h : NativeProjectedRun body Rd env p A bi entry s vals shadow cm final) :
    nativeProjectedClosedB body.ctx (A bi 0) = true := by
  cases h with
  | ret seg _ _ _ _ => exact nativeProjectedBlockB_closed seg.checked (Nat.zero_le _)
  | next seg _ _ _ _ _ _ _ _ _ => exact nativeProjectedBlockB_closed seg.checked (Nat.zero_le _)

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
        (fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp havail x hx)) file world hh
    exact ⟨outs, world, hp.trans (Star.single hr), hm, hcm, hlen, hout⟩
  | next seg hstep hsel hdest htgt hnd hcond hedgeB hparams rest ih =>
    obtain ⟨hargs, hkeep, hstable⟩ := nativeProjectedEdgeB_sound hedgeB rest.entryClosedB
    obtain ⟨file, world, hp, hh, hm, he, hf, ht, hs, hd⟩ := runPrefix seg ρ w held dfg mem
    have hstack := hs.trans (by simpa only [seg.starts] using seg.callers)
    obtain ⟨file', world', hedge, hh', hm'⟩ := body.projected_term_next hbase hdsem hMR hctx
      seg.source seg.lowered seg.term hf he ht hstack hstep hsel hdest htgt hnd
      (fun x y n hc => List.contains_iff_mem.mp (by simpa only [ht.symm.trans hc] using hcond))
      hargs hkeep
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
  | next seg hs _ _ _ _ _ _ _ _ ih =>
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
  have hclosed := nativeProjectedClosedB_sound h.entryClosedB
  obtain ⟨hnd, hparamB⟩ := hparam b hb
  have hdfg := nativeDFG_restrict (nativeEntryDFGB_sound hb henter hnd hparamB) hclosed
  obtain ⟨outs, w', hrun, hmem, hfree, hlen, hvals⟩ :=
    h.refines hbase hdsem hMR hctx hMRo hready hdefs hret file world hheld hdfg hw
  exact ⟨outs, w', hprefix.trans hrun, hmem, hfree, hlen, hvals⟩

/-- Check that no CLIF edge repeats the ABI entry setup. -/
def nativeProjectedNoEntryB (f : Clif.Function) : Bool :=
  f.blocks.all fun b => (Driver.succIds b.term).all fun id =>
    decide (Driver.blockIdx? f id ≠ some 0)

theorem nativeProjectedNoEntryB_sound {f : Clif.Function} (h : nativeProjectedNoEntryB f = true) :
    ∀ b ∈ f.blocks, ∀ id ∈ Driver.succIds b.term, Driver.blockIdx? f id ≠ some 0 := by
  simpa only [nativeProjectedNoEntryB, List.all_eq_true, decide_eq_true_eq] using h

/-- Returning original CLIF executions refine through the checked native
ABI and VCode without requiring a separately supplied source certificate. -/
theorem NativeCheckedBody.refines_runWith {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hM : MemRefines F fn.slotBase syms base) (hFP : MemRefinesFP (fun _ => True) F fn.slotBase base)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (hdefs : nativeBodyDefsB body = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    {name : String} {args vals : List Clif.Val} {cm cm' resultMem : Clif.Mem}
    {fr : Clif.Frame} {dests : List Nat} {locs : List ArgLoc} {area fuel : Nat} {pins : List (Reg × Reg)}
    (hfun : p.func? name = some f) (henter : Clif.enterFunc f args cm = .ok (fr, cm'))
    (hcheck : nativeEntryStaticB f body.ctx
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) body.vcode
      locs area dests pins = true)
    (hfixed : dests.all (fun d =>
      nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d) = true)
    (hcfg : nativeProjectedCFGB body (nativeProjectedAvailability body) = true)
    (hlayout : nativeProjectedLayoutB body (1 + (nativeStackSchedule dests locs args).length) = true)
    (hnoEntry : nativeProjectedNoEntryB f = true)
    (hread : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u → InitIn Rd u.mem)
    (hhidden : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      ∀ vs mem, Clif.step env p u = .done vs mem → ∃ shadow, u.frame.getMany (sretRet f) = .ok shadow)
    (hsource : Clif.runWith env p name args cm fuel = .returned vals resultMem)
    (ρ : Nat → CV) (w : Arm.ArmState) (hargs : NativeQArgsAtEntry F f.sig args w)
    (hstack : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hm : MR fr.slots cm' w) :
    ∃ (outs : List CV) (w' : Arm.ArmState) (shadow : List Clif.Val) (final : Clif.State),
      Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨0, 0, ρ, w⟩) (.ret outs w') ∧
      MR final.frame.slots final.mem w' ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  obtain ⟨b, _, hb, _, _, _, _, hfr⟩ := Opt.enterFunc_ok henter
  have row (b : Clif.Block) (h : f.entry? = some b) : f.blocks[0]? = some b := by
    change f.blocks.head? = some b at h
    cases he : f.blocks <;> simpa [he] using h
  have hzero := row b hb
  have hinit : Clif.initState p name args cm = .ok ⟨fr, [], cm'⟩ := by
    simp [Clif.initState, hfun, henter, Clif.Res.ofOption, Clif.Res.ok_bind, Clif.Res.pure_eq]
  have hs : Clif.runLoop env p fuel ⟨fr, [], cm'⟩ = .returned vals resultMem := by
    simpa only [Clif.runWith, hinit] using hsource
  obtain ⟨shadow, final, cert⟩ := body.projected_of_run hctx hready hcfg hlayout
    (nativeProjectedNoEntryB_sound hnoEntry) hread hhidden hzero
    (congrArg Clif.Frame.body hfr) (congrArg Clif.Frame.func hfr) (congrArg Clif.Frame.term hfr)
    rfl (.refl _) hs
  have hp : ∀ b, f.entry? = some b → (b.params.map Prod.fst).Nodup ∧ nativeEntryDFGB body.ctx b = true :=
    fun _ hb =>
      let h := nativeProjectedCFGB_block hcfg (row _ hb)
      ⟨h.1, h.2.1⟩
  obtain ⟨_, outs, world, hrun, hmem, hfree, hlen, hout⟩ :=
    NativeProjectedRun.refines_entry hbase hdsem hMR hM hFP hctx hMRo hready hdefs hret hfun henter
      hp hcheck hfixed (by simpa using cert) ρ w hargs hstack hm
  exact ⟨outs, world, shadow, final, hrun, hmem, hfree, hlen, hout⟩

private theorem nativeRun_last {α : Type} {r : α → α → Prop} {a c : α}
    (h : Star r a c) (hne : a ≠ c) : ∃ b, Star r a b ∧ r b c := by
  induction h with
  | refl a => exact (hne rfl).elim
  | @step a mid c first rest ih =>
    by_cases he : mid = c
    · subst he
      exact ⟨a, .refl _, first⟩
    · obtain ⟨b, hp, hl⟩ := ih he
      exact ⟨b, .step first hp, hl⟩

/-- Preserve the completed native run, including its actual ABI return pins,
through checked preparation. -/
theorem nativePreparedReturn {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {vc vcp : VCode} (hds : Driver.DriverSem base) (hp : Driver.prepCheck vc vcp = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    {ρ : Nat → CV} {w w' : Arm.ArmState} {outs : List CV}
    (h : Star (VStep vc (nativeQSem F Rd fn base)) (.run ⟨0, 0, ρ, w⟩) (.ret outs w')) :
    ∃ pins, Driver.VRetFrom vcp (nativeQSem F Rd fn base) ⟨0, 0, ρ, w⟩ pins outs w' ∧
      Star (VStep vcp (nativeQSem F Rd fn base)) (.run ⟨0, 0, ρ, w⟩) (.ret outs w') := by
  obtain ⟨_, hprefix, hlast⟩ := nativeRun_last h (by intro he; cases he)
  cases hlast with
  | step hb hi ho hs hlen hn =>
    cases hn with
    | @ret pins he =>
      cases he
      have hpr := (Driver.prep_sound (nativeQSem_driver hds) hp ρ w).1
        pins _ _ ⟨_, _, _, _, _, _, _, hprefix, hb, hi, ho, rfl, hs⟩
      refine ⟨pins, hpr, ?_⟩
      obtain ⟨b, k, file, world, vb, ops, outputs, hpre, hblock, hi', ho', hv, hsem⟩ := hpr
      rw [hret] at hs hsem
      have hd : (ops.toList.filter Operand.isDef).length = 0 := by
        have he := Except.ok.inj (ho'.symm.trans ho)
        rw [he, ← hlen]
        exact congrArg List.length (congrArg Prod.fst (Option.some.inj hs.symm))
      apply hpre.trans
      refine Star.single (VStep.step hblock hi' ho' (hret pins _ _) (by simp [hd]) ?_)
      have hw := congrArg (fun p : List CV × Arm.ArmState × Ctl => p.2.1) (Option.some.inj hsem)
      unfold vuses at hv
      change world = w' at hw
      rw [hv, ← hw]
      exact VNext.ret rfl

private theorem nativeAllocStar {V W : Type} {vc : VCode} {rf : RFunc} {sem : ISem V W}
    {keep : Reg → V → V} {R : MConf V W → VConf V W → Prop}
    (hR : IsSimulation vc rf sem keep R) {v v' : VConf V W}
    (hv : Star (VStep vc sem) v v') {m : MConf V W} (hm : R m v) :
    ∃ m', Star (MStep vc sem keep rf) m m' ∧ R m' v' := by
  have one : ∀ {a b}, VStep vc sem a b → ∀ k (c : MConf V W), c.measure ≤ k → R c a →
      ∃ c', Star (MStep vc sem keep rf) c c' ∧ R c' b := by
    intro a b hs k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro c hk hc
      obtain ⟨c', hc'⟩ := hR.progress hc hs
      rcases hR.step hc hc' with ⟨hr, hlt⟩ | ⟨b', hb', hr⟩
      · obtain ⟨c'', ht, he⟩ := ih c'.measure (by omega) c' (Nat.le_refl _) hr
        exact ⟨c'', .step hc' ht, he⟩
      · exact ⟨c', Star.single hc', VStep_det hb' hs ▸ hr⟩
  induction hv generalizing m with
  | refl => exact ⟨m, .refl _, hm⟩
  | step hs _ ih =>
    obtain ⟨m', hp, hr⟩ := one hs m.measure m (Nat.le_refl _) hm
    obtain ⟨m'', ht, hf⟩ := ih hr
    exact ⟨m'', hp.trans ht, hf⟩

/-- Checked allocation realizes the prepared native return. Callee saves
are restored only to their ABI-preserved part (`ckeep`). -/
theorem nativeAllocatedReturn {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {vc vcp : VCode} {rf : RFunc} (hds : Driver.DriverSem base)
    (hp : Driver.prepCheck vc vcp = true) (ha : AllocChecked vcp rf)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    (m : Loc → CV) (w : Arm.ArmState) {post : List CV → Arm.ArmState → Prop}
    (h : ∀ ρ, ∃ outs w', Star (VStep vc (nativeQSem F Rd fn base)) (.run ⟨0, 0, ρ, w⟩)
      (.ret outs w') ∧ post outs w') :
    ∃ outs m' w', Star (MStep vcp (nativeQSem F Rd fn base) ckeep rf)
      (MConf.init rf m w) (.ret outs m' w') ∧ post outs w' ∧
      ∀ r ∈ calleeSaved, ckeep r (m' (.reg r)) = ckeep r (m (.reg r)) := by
  obtain ⟨ρ, R, hR, hi, hsave⟩ :=
    allocChecked_sound vcp rf (nativeQSem F Rd fn base) ckeep ha m w
  obtain ⟨outs, w', hv, hpost⟩ := h ρ
  obtain ⟨_, _, hprep⟩ := nativePreparedReturn hds hp hret hv
  obtain ⟨c, hsteps, hc⟩ := nativeAllocStar hR hprep hi
  cases c with
  | run s =>
    obtain ⟨_, he⟩ := hR.run hc
    cases he
  | halt _ => cases hR.halt hc
  | ret vs m' world =>
    have he := VConf.ret.inj (hR.ret hc)
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨outs, m', w', hsteps, hpost, hsave hc⟩

/-- Relate the original interpreter directly to accepted allocated native
code, without supplying a source trace or trusting allocator output. -/
theorem NativeCheckedBody.allocated_refines_runWith {F Rd : BitVec 64 → Prop} {fn : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hM : MemRefines F fn.slotBase syms base) (hFP : MemRefinesFP (fun _ => True) F fn.slotBase base)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (hdefs : nativeBodyDefsB body = true)
    (hret : ∀ pins us w, nativeQSem F Rd fn base (.rets pins) us w = some ([], w, .ret))
    {vcp : VCode} {rf : RFunc} (hp : Driver.prepCheck body.vcode vcp = true) (ha : AllocChecked vcp rf)
    {name : String} {args vals : List Clif.Val} {cm cm' resultMem : Clif.Mem}
    {fr : Clif.Frame} {dests : List Nat} {locs : List ArgLoc} {area fuel : Nat} {pins : List (Reg × Reg)}
    (hfun : p.func? name = some f) (henter : Clif.enterFunc f args cm = .ok (fr, cm'))
    (hcheck : nativeEntryStaticB f body.ctx
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) body.vcode
      locs area dests pins = true)
    (hfixed : dests.all (fun d =>
      nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d) = true)
    (hcfg : nativeProjectedCFGB body (nativeProjectedAvailability body) = true)
    (hlayout : nativeProjectedLayoutB body (1 + (nativeStackSchedule dests locs args).length) = true)
    (hnoEntry : nativeProjectedNoEntryB f = true)
    (hread : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u → InitIn Rd u.mem)
    (hhidden : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      ∀ vs mem, Clif.step env p u = .done vs mem → ∃ shadow, u.frame.getMany (sretRet f) = .ok shadow)
    (hsource : Clif.runWith env p name args cm fuel = .returned vals resultMem)
    (m : Loc → CV) (w : Arm.ArmState) (hargs : NativeQArgsAtEntry F f.sig args w)
    (hstack : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hm : MR fr.slots cm' w) :
    ∃ (outs : List CV) (m' : Loc → CV) (w' : Arm.ArmState) (shadow : List Clif.Val) (final : Clif.State),
      Star (MStep vcp (nativeQSem F Rd fn base) ckeep rf) (MConf.init rf m w) (.ret outs m' w') ∧
      (∀ r ∈ calleeSaved, ckeep r (m' (.reg r)) = ckeep r (m (.reg r))) ∧
      MR final.frame.slots final.mem w' ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a := by
  let post := fun (outs : List CV) (w' : Arm.ArmState) => ∃ (shadow : List Clif.Val) (final : Clif.State),
    MR final.frame.slots final.mem w' ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
    outs.length = (vals ++ shadow).length ∧
    ∀ (j : Nat) v, (vals ++ shadow)[j]? = some v → ∃ a, outs[j]? = some a ∧ VHolds v a
  obtain ⟨outs, m', world, hsteps, ⟨shadow, final, hmem, hfree, hlen, hout⟩, hsave⟩ :=
    nativeAllocatedReturn hdsem hp ha hret m w (post := post) fun ρ => by
      obtain ⟨outs, world, shadow, final, hrun, hmem, hfree, hlen, hout⟩ :=
        body.refines_runWith hbase hdsem hMR hM hFP hctx hMRo hready hdefs hret hfun henter
          hcheck hfixed hcfg hlayout hnoEntry hread hhidden hsource ρ w hargs hstack hm
      exact ⟨outs, world, hrun, shadow, final, hmem, hfree, hlen, hout⟩
  exact ⟨outs, m', world, shadow, final, hsteps, hsave, hmem, hfree, hlen, hout⟩

end E2E
