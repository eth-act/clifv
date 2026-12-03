import FV.E2E.NativeReceiptArtifact
import FV.E2E.LinkArm
import FV.E2E.CallReturnPins
import FV.Backend.Proof.AbiClassRegs

namespace E2E

open Backend Backend.Proof

/-- Check the pinned direct-call receipt against its source ABI rows. -/
def nativeDirectCallReceiptB (ctx : Ctx) (fn : Clif.FnRef) (args : List Clif.ValueId)
    (r : LowerStmtReceipt) : Bool :=
  match ctx.func.extern? fn with
  | none => false
  | some ext =>
    match sigArgLocsWithQMem true ext.sig, ext.sig.params.mapM nativeQArgBytes,
        args.mapM ctx.valueReg?, retRegsC (ext.sig.returns.map retClass) 0 0 with
    | .ok (locs, area), .ok bytes, some regs, some pins =>
      let rows := (locs.zip regs).zip bytes
      let cs := ext.sig.returns.map retClass
      let info : CallInfo := ⟨.sym ext.name, argRegPairs rows, callDefsC (outDefsC r.before.nextVreg pins cs)⟩
      decide (args.length = locs.length) && decide (r.results = outRegsC r.before cs) &&
        decide (r.after.nextVreg = r.before.nextVreg + cs.length) &&
        decide (r.after.outgoing = max r.before.outgoing area) &&
        decide (r.after.emitted = r.before.emitted ++ (nativeArgStores rows ++ [MInst.call info]).toArray) &&
        nativeMemoryReplayB ctx r
    | _, _, _, _ => false

theorem nativeDirectCallReceiptB_sound {ctx : Ctx} {fn : Clif.FnRef}
    {args : List Clif.ValueId} {r : LowerStmtReceipt}
    (h : nativeDirectCallReceiptB ctx fn args r = true) :
    ∃ ext locs area bytes regs pins,
      ctx.func.extern? fn = some ext ∧ sigArgLocsWithQMem true ext.sig = .ok (locs, area) ∧
      ext.sig.params.mapM nativeQArgBytes = .ok bytes ∧ args.mapM ctx.valueReg? = some regs ∧
      retRegsC (ext.sig.returns.map retClass) 0 0 = some pins ∧
      args.length = locs.length ∧ r.results = outRegsC r.before (ext.sig.returns.map retClass) ∧
      r.after.nextVreg = r.before.nextVreg + ext.sig.returns.length ∧
      r.after.outgoing = max r.before.outgoing area ∧
      (let rows := (locs.zip regs).zip bytes
       let defs := outDefsC r.before.nextVreg pins (ext.sig.returns.map retClass)
       let info : CallInfo := ⟨.sym ext.name, argRegPairs rows, callDefsC defs⟩
       r.after.emitted = r.before.emitted ++ (nativeArgStores rows ++ [MInst.call info]).toArray) ∧
      runTerm ctx "lower" [.inst r.inst] r.before = .ok (some (.regsVec r.results), r.after, r.trace) := by
  unfold nativeDirectCallReceiptB at h
  split at h
  · cases h
  · rename_i ext he
    split at h
    · rename_i locs area bytes regs pins hl hb hr hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map] at h
      obtain ⟨⟨⟨⟨⟨ha, hres⟩, hfresh⟩, ho⟩, hem⟩, hreplay⟩ := h
      exact ⟨ext, locs, area, bytes, regs, pins, he, hl, hb, hr, hp, ha, hres, hfresh, ho, hem,
        nativeMemoryReplayB_sound hreplay⟩
    · cases h

/-- A mixed body checks each original statement against its own receipt.
The call branch checks code shape, not the linked callee's behavior. -/
def nativeMixedStatementReadyB {f : Clif.Function} (body : NativeCheckedBody f)
    (stmt : Clif.Stmt) (r : LowerStmtReceipt) : Bool :=
  match stmt.inst with
  | .call fn args =>
    decide (r.before.emitted = #[]) && decide (stmt.results.Nodup) &&
      decide (body.state.alias.size ≤ r.before.nextVreg) && nativeDirectCallReceiptB body.ctx fn args r
  | _ => nativeStatementReadyB body stmt r

def nativeMixedBodyReadyB {f : Clif.Function} (body : NativeCheckedBody f) : Bool :=
  body.state.receipts.all fun r =>
    ((body.ctx.insts[r.inst]?).bind (fun info =>
      info.clif.map fun inst => nativeMixedStatementReadyB body ⟨info.results, inst⟩ r)).getD false

theorem nativeMixedBodyReadyB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    (h : nativeMixedBodyReadyB body = true) {i bi : Nat} {stmt : Clif.Stmt} {r : LowerStmtReceipt}
    (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt))
    (hr : body.state.receipts[i]? = some r) :
    nativeMixedStatementReadyB body stmt r = true := by
  obtain ⟨r', info, _, hr', _, hi, hc, hres, _, _, _⟩ := body.statement hs
  rw [hr] at hr'
  cases hr'
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hr
  have hcheck := Array.all_eq_true.mp h i hlt
  rw [hget] at hcheck
  cases stmt
  simpa [hi, hc, hres] using hcheck

theorem nativeMixedStatementReadyB_cases {f : Clif.Function} {body : NativeCheckedBody f}
    {stmt : Clif.Stmt} {r : LowerStmtReceipt} (h : nativeMixedStatementReadyB body stmt r = true) :
    nativeStatementReadyB body stmt r = true ∨
      ∃ fn args, stmt.inst = .call fn args ∧ r.before.emitted = #[] ∧ stmt.results.Nodup ∧
        body.state.alias.size ≤ r.before.nextVreg ∧ nativeDirectCallReceiptB body.ctx fn args r = true := by
  unfold nativeMixedStatementReadyB at h
  split at h
  · rename_i fn args he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr ⟨fn, args, he, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact .inl h

/-- Successful receipt validation gives exactly the statement forms used
by the atomic source-block interpreter. -/
theorem NativeCheckedBody.mixed_block_forms {f : Clif.Function} (body : NativeCheckedBody f)
    {bi : Nat} {b : Clif.Block} (hb : f.blocks[bi]? = some b)
    (hready : nativeMixedBodyReadyB body = true) :
    ∀ stmt ∈ b.body, nativeNonCallB stmt.inst = true ∨ ∃ fn args, stmt.inst = .call fn args := by
  intro stmt hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨r, hr, _⟩ := body.statement_at hb (List.getElem?_eq_some_iff.mp hj).1
  rcases nativeMixedStatementReadyB_cases (nativeMixedBodyReadyB_sound hready (nativeSourceAt hb hj) hr) with
    hnon | ⟨fn, args, he, _⟩
  · exact .inl (nativeStatementReadyB_sound hnon).2.2.2.1
  · exact .inr ⟨fn, args, he⟩

/-- The receipt's fresh typed outputs hold the linked callee's declared
results after the direct call's definition update. -/
theorem nativeDirectCallReceipt_results {ctx : Ctx} {fn : Clif.FnRef}
    {args : List Clif.ValueId} {r : LowerStmtReceipt} {ext : Clif.ExtFunc}
    {fr : Clif.Frame} {ρ : Nat → CV} {vals : List Clif.Val} {outs : List CV}
    (h : nativeDirectCallReceiptB ctx fn args r = true)
    (hext : ctx.func.extern? fn = some ext)
    (hlen : vals.length = ext.sig.returns.length) (hhold : AllHold vals outs) :
    ∃ pins, retRegsC (ext.sig.returns.map retClass) 0 0 = some pins ∧
      ResultsHeld r.before.nextVreg fr r.results vals
        (writeV ρ ((callDefOpsC (outDefsC r.before.nextVreg pins (ext.sig.returns.map retClass))).zip outs)) := by
  obtain ⟨e, _, _, _, _, pins, he, _, _, _, hp, _, hres, _, _, _, _⟩ :=
    nativeDirectCallReceiptB_sound h
  rw [hext] at he
  cases he
  refine ⟨pins, hp, ?_⟩
  rw [hres]
  exact resultsHeld_callC (retRegsC_pins hp).1 (by simpa using hlen) hhold

private theorem nativeCall_valueRegs {f : Clif.Function} {ctx : Ctx}
    (hctx : CtxInvT f ctx true) :
    ∀ {args : List Nat} {regs : List Reg}, args.mapM ctx.valueReg? = some regs →
      regs = args.map fun x => .vreg x (valClassOf ctx x)
  | [], _, h => by simpa using h.symm
  | x :: xs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, rs, hrs, rfl⟩ := h
    rw [hctx.valueReg x r hr, nativeCall_valueRegs hctx hrs]
    rfl

/-- Apply the native direct-call fragment proof to the exact instructions
in the pinned selector's checked statement receipt. -/
theorem nativeDirectCallReceipt_lowerInstOk {F Rd : BitVec 64 → Prop}
    {ctx : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {syms : String → Option Nat} {f : Clif.Function} {lctx : Ctx}
    {fn : Clif.FnRef} {args results : List Nat} {r : LowerStmtReceipt}
    {ext : Clif.ExtFunc} {locs : List ArgLoc} {bytes : List Nat} {area : Nat}
    (hcheck : nativeDirectCallReceiptB lctx fn args r = true) (hctx : nativeQCtxCheck f lctx = true)
    (he : lctx.func.extern? fn = some ext)
    (hl : sigArgLocsWithQMem true ext.sig = .ok (locs, area))
    (hb : ext.sig.params.mapM nativeQArgBytes = .ok bytes)
    (hempty : r.before.emitted = #[])
    (hM : MemRefinesR Rd F ctx.slotBase syms base) (hFP : MemRefinesFP Rd F ctx.slotBase base)
    (hMR : MRStable F MR) (hOut : OutArgsOk F area MR)
    (letcls : ∀ e ∈ stackEnts ((locs.zip args).zip bytes),
      (valClassOf lctx e.2.1 = .int ∧ (e.2.2 = 1 ∨ e.2.2 = 2 ∨ e.2.2 = 4 ∨ e.2.2 = 8)) ∨
      (valClassOf lctx e.2.1 = .float ∧ (e.2.2 = 4 ∨ e.2.2 = 8 ∨ e.2.2 = 16)))
    (hcall : ∀ pins, retRegsC (ext.sig.returns.map retClass) 0 0 = some pins →
      let L := liftC (valClassOf lctx) (regPairsOf ((locs.zip args).zip bytes))
      let D := outDefsC r.before.nextVreg pins (ext.sig.returns.map retClass)
      ∀ fr cm ρ vals cm', fr.func = lctx.func → ValsHeld fr ρ → DFGCons lctx fr →
        instOutcome env p fr cm (.call fn args) = .ok (vals, cm') →
        vals.length = ext.sig.returns.length ∧ ∀ mid, MR fr.slots cm mid →
          (∀ e ∈ stackEnts ((locs.zip args).zip bytes),
            Arm.read_mem_bytes e.2.2 (spOf mid + BitVec.ofNat 64 e.1) mid =
              (ρ e.2.1).setWidth (e.2.2 * 8)) →
          ∃ outs t, nativeQSem F Rd ctx base (.call ⟨.sym ext.name, argPairsC L, callDefsC D⟩)
            (L.map (ρ ·.1)) mid = some (outs, t, .next) ∧ AllHold vals outs ∧ MR fr.slots cm' t) :
    LowerInstOkR Rd (nativeQSem F Rd ctx base) MR env p lctx (.call fn args) results
      r.before r.results r.after r.after.emitted.toList := by
  obtain ⟨e, ls, a, bs, rs, pins, he', hl', hb', hrs, hp, hlen, hres, hfresh, _, hem, _⟩ :=
    nativeDirectCallReceiptB_sound hcheck
  rw [he] at he'
  cases he'
  obtain ⟨hls, ha⟩ := Prod.mk.inj (Except.ok.inj (hl'.symm.trans hl))
  have hbs := Except.ok.inj (hb'.symm.trans hb)
  subst ls a bs
  dsimp only at hem
  rw [nativeCall_valueRegs (nativeQCtxCheck_sound hctx) hrs, hempty, Array.empty_append,
    zip3_map, argRegPairs_mapC,
    ← zip3_map (fun x => Reg.vreg x (valClassOf lctx x)) locs args bytes] at hem
  obtain ⟨bs, ls, a, hbs, hls, _, _, _, hslots, _⟩ :=
    nativeQStackLayoutB_sound (nativeQStackLayoutB_complete hl)
  obtain ⟨hls', ha'⟩ := Prod.mk.inj (Except.ok.inj (hls.symm.trans hl))
  have hbs' := Except.ok.inj (hbs.symm.trans hb)
  subst ls a bs
  rw [hres, hem, List.toList_toArray]
  exact nativeDirectCall_lowerInstOk (base := withQSelect base) hM hFP hMR hOut
    (valClassOf lctx) locs args bytes hlen.symm
    hslots letcls (retRegsC_pins hp).1 (by simpa using hfresh)
    (by simpa only [List.length_map, nativeQSem] using hcall pins hp)

/-- Check that all returns in the prepared code use the same ABI pins.
Use `retRegsK`, not `abiRetRegs`: an implicit sret result is in x8. -/
def nativeReturnPinsB (sig : Clif.Signature) (vc : VCode) : Bool :=
  match retRegsK sig.returns.length ((sigRets sig).map retClass) with
  | none => false
  | some regs => vc.blocks.all fun b => b.insts.all fun
      | .rets pins => decide (pins.map Prod.snd = regs)
      | _ => true

theorem nativeReturnPinsB_sound {sig : Clif.Signature} {vc : VCode}
    (h : nativeReturnPinsB sig vc = true)
    {b k : Nat} {vb : VBlock} {pins : List (Reg × Reg)}
    (hb : vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some (.rets pins)) :
    retRegsK sig.returns.length ((sigRets sig).map retClass) = some (pins.map Prod.snd) := by
  unfold nativeReturnPinsB at h
  split at h
  · contradiction
  · rename_i regs hregs
    have he := (array_all_iff _ _).1 ((array_all_iff _ _).1 h b vb hb) k (.rets pins) hi
    have hp : pins.map Prod.snd = regs := of_decide_eq_true he
    exact hregs.trans (congrArg some hp.symm)

/-- Package the native return observations into the shared AAPCS64 contract. -/
theorem nativeArmRet {ra : BitVec 64} {s t : Arm.ArmState}
    (hpc : Arm.r .PC t = ra) (herr : Arm.r .ERR t = .None)
    (hsp : spv t = spv s) (hfp : xreg 29 t = xreg 29 s)
    (hsave : ∀ r ∈ calleeSaved, slotVal t r = slotVal s r) : ArmRet ra s t := by
  refine ⟨hpc, herr, hsp, ?_, ?_⟩
  · intro j hj
    simp only [calleeSavedX, List.mem_map, List.mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    by_cases he : i = 10
    · subst i; exact hfp
    · exact hsave (.x (19 + i)) (calleeSaved_x (by omega) (by omega)).1
  · intro j hj₁ hj₂
    exact hsave (.v j) (calleeSaved_v hj₁ hj₂).1

/-- Trace the first source block of an original returning linked run in the
atomic per-activation environment. The original run determines the final
values and memory; representing calls atomically does not change either. -/
theorem nativeLinkedRun_block_atomicDirect {P : Clif.Program} {base : Clif.Env}
    {f : Clif.Function} {syms : String → Option Nat} {M N : Nat} {s : Clif.State}
    {vals : List Clif.Val} {cm : Clif.Mem}
    (hnd : (P.funcs.map (·.name)).Nodup) (hf : f ∈ P.funcs)
    (hP : ∀ g ∈ P.funcs, Clif.LinkFree g)
    (hio : ¬ Clif.IndFree f → Clif.IndScope P base syms)
    (hN : N ≤ M + 1) (hI : Clif.LInv P s) (hIf : Clif.LInv (P.only f) s)
    (hsy : ¬ Clif.IndFree f → s.mem.symbols = syms)
    {bi : Nat} {b : Clif.Block} {body : NativeCheckedBody f}
    (hb : f.blocks[bi]? = some b) (hbody : s.frame.body = b.body)
    (hready : nativeMixedBodyReadyB body = true)
    (hrun : Clif.runLoop base P N s = .returned vals cm) :
    let env := Clif.linkEnvN P base M
    ∃ (trace : Nat → Clif.State) (remaining : Nat), trace 0 = s ∧
      (∀ j < s.frame.body.length, Clif.step env P.bare (trace j) = .next (trace (j + 1))) ∧
      (∀ j ≤ s.frame.body.length, (trace j).frame.body = s.frame.body.drop j ∧
        Clif.runLoop env P.bare (s.frame.body.length - j + remaining) (trace j) = .returned vals cm ∧
        (trace j).frame.func = s.frame.func ∧ (trace j).frame.slots = s.frame.slots ∧
        (trace j).frame.term = s.frame.term ∧ (trace j).callers = s.callers) ∧
      Clif.runLoop env P.bare remaining (trace s.frame.body.length) = .returned vals cm ∧
      (∀ {Rd : BitVec 64 → Prop}, s.frame.func = body.ctx.func →
        (∀ j < b.body.length, InitIn Rd (trace j).mem) →
        ∀ {F : BitVec 64 → Prop} {ctx : FnCtx} {sem : Sem} {MR : MemRelT}
          {entry : Nat} {vb : VBlock} {A : Nat → List Clif.ValueId},
            Refines F sem → Driver.DriverSem sem → MRStable F MR →
            nativeQCtxCheck f body.ctx = true → MemRelOk F ctx.slotBase syms f MR →
            nativeBodyDefsB body = true →
            body.vcode.blocks[bi]? = some vb →
            nativeBlockLayoutB body bi (nativeBlockStart f bi) entry = true →
            (∀ j fn args results r', j < b.body.length →
              (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, { results, inst := .call fn args }) →
              body.state.receipts[nativeBlockStart f bi + j]? = some r' →
              nativeDirectCallReceiptB body.ctx fn args r' = true → r'.before.emitted = #[] →
              LowerInstOkR Rd (nativeQSem F Rd ctx sem) MR env P.bare body.ctx (.call fn args) results
                r'.before r'.results r'.after r'.after.emitted.toList) →
            (∀ j < b.body.length, ∀ stmt,
              (Driver.nativeSourceStmts f)[nativeBlockStart f bi + j]? = some (bi, stmt) →
              (∀ x ∈ Driver.instArgs stmt.inst, x ∈ A j) ∧
              (∀ x ∈ A (j + 1), x ∈ A j ∨ x ∈ stmt.results) ∧ (∀ x ∈ stmt.results, x ∉ A j)) →
            (∀ j ≤ b.body.length, ∀ x ∈ A j, ∀ d info cl,
              body.ctx.defInst? x = some d → body.ctx.insts[d]? = some info → info.clif = some cl →
              pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ A j) →
            (∀ j < b.body.length, ∀ r', body.state.receipts[nativeBlockStart f bi + j]? = some r' →
              ∀ x ∈ A j, ¬ (r'.before.nextVreg ≤ nativeResolvedNum body.state.alias
                (body.state.alias.size + 1) x ∧ nativeResolvedNum body.state.alias
                (body.state.alias.size + 1) x < r'.after.nextVreg)) →
            ∀ (ρ : Nat → CV) (w : Arm.ArmState),
              let gn := nativeResolvedNum body.state.alias (body.state.alias.size + 1)
              let n := b.body.length
              ValsHeld (Driver.restrict s.frame (A 0)) (ρ ∘ gn) →
              MR s.frame.slots s.mem w → DFGCons body.ctx (Driver.restrict s.frame (A 0)) →
              ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd ctx sem)) (.run ⟨bi, entry, ρ, w⟩)
                (.run ⟨bi, vb.insts.size - 1, ρ', w'⟩) ∧
                ValsHeld (Driver.restrict (trace n).frame (A n)) (ρ' ∘ gn) ∧
                MR (trace n).frame.slots (trace n).mem w' ∧
                DFGCons body.ctx (Driver.restrict (trace n).frame (A n))) := by
  obtain ⟨m, hm⟩ := Clif.runLoop_linkN (E := Clif.linkEnvN P base M) M hnd hf hP hio
    rfl rfl (fun _ _ => rfl) (fun _ _ _ => rfl) N s hN hI hIf hsy
    (fun msg => by rw [hrun]; intro hc; cases hc)
    (by rw [hrun]; intro hc; cases hc)
  have hforms : ∀ stmt ∈ s.frame.body,
      nativeNonCallB stmt.inst = true ∨ ∃ fn args, stmt.inst = .call fn args := by
    rw [hbody]
    exact body.mixed_block_forms hb hready
  obtain ⟨trace, remaining, hstart, _, hsteps, hpoints, hrest⟩ :=
    nativeRunLoop_block_atomicDirect rfl hforms (fun _ => Clif.Program.bare_func? _ _) (hm.trans hrun)
  refine ⟨trace, remaining, hstart, hsteps, hpoints, hrest, ?_⟩
  · intro Rd hfunc hread
    have hlen : s.frame.body.length = b.body.length := congrArg List.length hbody
    obtain ⟨r, hr, _, htrace⟩ := body.trace_of_suffixes hb
      (s := trace) (env := Clif.linkEnvN P base M) (p := P.bare)
      (fun j hj => by simpa only [hbody] using (hpoints j (by omega)).1)
      (fun j hj => hsteps j (by omega))
      (fun j hj => (hpoints j (by omega)).2.2.1.trans hfunc) hread
    intro F ctx sem MR entry vb A hbase hdsem hMR hctx hMRo hdefs hv hlayout hlower hflow hclosed
      hno ρ w gn n hheld hm hd
    rw [← hstart] at hheld hm hd
    refine body.projected_mixed_prefix hbase hdsem hMR hctx hMRo hdefs hb hv hlayout hr htrace
      hflow hclosed ?_ ρ w (fun j hj => hno j hj (r j) (hr j hj)) hheld hm hd
    intro j hj
    have hjb := List.getElem?_eq_getElem hj
    have hs := nativeSourceAt hb hjb
    rcases nativeMixedStatementReadyB_cases (nativeMixedBodyReadyB_sound hready hs (hr j hj)) with
      hnon | ⟨fn, args, he, hempty, hnd, hlo, hcheck⟩
    · exact .inl fun stmt hs' => (Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))).2 ▸ hnon
    · let results := b.body[j].results
      have hstmt : b.body[j] = { results, inst := .call fn args } := by
        rcases h : b.body[j] with ⟨rs, inst⟩
        simp only [h] at he
        change (⟨rs, inst⟩ : Clif.Stmt) = ⟨(b.body[j]).results, .call fn args⟩
        rw [h, he]
      rw [hstmt] at hs
      have hlt : j < s.frame.body.length := by omega
      obtain ⟨hpre, hrun', _⟩ := hpoints j (Nat.le_of_lt hlt)
      rw [hbody, List.drop_eq_getElem_cons hj, hstmt] at hpre
      rw [show s.frame.body.length - j + remaining =
        (s.frame.body.length - (j + 1) + remaining) + 1 by omega] at hrun'
      obtain ⟨ext, callee, inputs, outputs, mem, regs, href, hargs, hin, henv, hout, hty, hregs, hnext⟩ :=
        nativeAtomicDirectCall_result hpre (fun ext _ => Clif.Program.bare_func? _ ext.name) hrun'
      exact .inr ⟨fn, args, results, _, ext, inputs, outputs, mem, callee, regs, hs, hpre,
        href, hargs, hin, Clif.Program.bare_func? _ _, henv, hout, hty, hregs,
        Clif.StepResult.next.inj ((hsteps j hlt).symm.trans hnext),
        hnd, hlo, hlower j fn args results (r j) hj hs (hr j hj) hcheck hempty⟩

/-- Read native callee results at the physical return pins in order. The
caller-visible prefix excludes hidden returns, without narrowing SIMD bits. -/
theorem nativeLinkedReturn_prefixHold {t : Arm.ArmState} {pins : List (Reg × Reg)}
    {vals shadow : List Clif.Val} (hlen : pins.length = (vals ++ shadow).length)
    (hout : ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
      ∃ reg pin, pins[i]? = some (reg, pin) ∧ VHolds v (regVal t pin)) :
    PrefixHold vals (pins.map fun pin => regVal t pin.2) := by
  refine ⟨by simp [hlen], ?_⟩
  intro i v x hv hx
  have hi := (List.getElem?_eq_some_iff.mp hv).1
  have hv' : (vals ++ shadow)[i]? = some v := by
    rwa [List.getElem?_append_left hi]
  obtain ⟨reg, pin, hp, hval⟩ := hout i v hv'
  rw [List.getElem?_map, hp] at hx
  cases hx
  exact hval

/-- Read the linked native callee's visible results using the caller's
declared result registers, after checking their agreement with callee pins. -/
theorem nativeLinkedReturn_allHold_defs {t : Arm.ArmState} {pins : List (Reg × Reg)}
    {definitions : List (Reg × Nat)} {vals shadow : List Clif.Val}
    (hlen : pins.length = (vals ++ shadow).length)
    (hout : ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
      ∃ reg pin, pins[i]? = some (reg, pin) ∧ VHolds v (regVal t pin))
    (hmatch : CallReturnPins definitions (pins.map Prod.snd))
    (hdefs : definitions.length = vals.length) :
    AllHold vals (definitions.map fun d => regVal t d.1) := by
  apply hmatch.allHold_defs hdefs
  simpa only [List.map_map, Function.comp_def] using nativeLinkedReturn_prefixHold hlen hout

/-- The direct call instruction exposes only the declared return prefix;
hidden ABI results do not overwrite additional caller definitions. -/
theorem nativeLinkedReturn_direct_sem {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {X : ExtSem}
    {s t : Arm.ArmState} {name : String} {us ds : List (Reg × Reg)} {uses : List CV}
    {pins : List (Reg × Reg)} {vals shadow : List Clif.Val}
    {sig : Clif.Signature} {vc : VCode} {b k : Nat} {vb : VBlock}
    (hcheck : nativeReturnPinsB sig vc = true)
    (hb : vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some (.rets pins))
    (hcall : X.call (some name) uses s =
      (retRegsK sig.returns.length ((sigRets sig).map retClass)).map
        (fun regs => (regs.map (regVal t), t)))
    (hlen : pins.length = (vals ++ shadow).length)
    (hout : ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
      ∃ reg pin, pins[i]? = some (reg, pin) ∧ VHolds v (regVal t pin))
    (hdefs : ds.length = vals.length) :
    ∃ outs, nativeQSem F Rd ctx (csem F ctx X) (.call ⟨.sym name, us, ds⟩) uses s =
        some (outs, t, .next) ∧ AllHold vals outs := by
  let xs := pins.map fun p => regVal t p.2
  refine ⟨xs.take ds.length, ?_, ?_⟩
  · change (X.call (some name) uses s).map (fun p => (p.1.take ds.length, p.2, Ctl.next)) = _
    rw [hcall, nativeReturnPinsB_sound hcheck hb hi]
    simp [xs, List.map_map, Function.comp_def]
  · rw [hdefs]
    exact ((nativeLinkedReturn_prefixHold hlen hout).take (Nat.le_refl _)).allHold
      (by simp [hlen])

/-- Canonical native caller: overlay only register-passed arguments, leaving
the outgoing stack image in the world supplied by the caller. -/
noncomputable def nativeCanon (L : LinkSys) (locs : List ArgLoc)
    (uses : List CV) (w : Arm.ArmState) : Arm.ArmState :=
  Arm.w .PC (L.raStar - 4)
    (placeArgs (locs.filterMap fun | .reg r => some r | .stack _ => none) uses (L.withImg w))

private theorem placeArgs_mixed_at :
    ∀ (rs : List Reg) (us : List CV) (s : Arm.ArmState) {i : Nat} {r : Reg} {v : CV},
      rs.Nodup → (∀ q ∈ rs, PlainReg q) → rs[i]? = some r → us[i]? = some v →
      regVal (placeArgs rs us s) r = normVal r v
  | [], _, _, _, _, _, _, _, hr, _ => by simp at hr
  | _ :: _, [], _, _, _, _, _, _, _, hu => by simp at hu
  | q :: rs, u :: us, s, i, r, v, hnd, hp, hr, hu => by
    rw [placeArgs_cons]
    have htail : ∀ q ∈ rs, PlainReg q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hu
      subst r v
      change regVal ((rs.zip us).foldl (fun s p => setReg s p.1 p.2) (setReg s q u)) q = _
      have hq := hp q List.mem_cons_self
      rw [regVal_foldl_other hq _ _ _ htail (List.nodup_cons.mp hnd).1,
        regVal_setReg_self hq]
    | succ i =>
      exact placeArgs_mixed_at rs us _ (List.nodup_cons.mp hnd).2 htail hr hu

/-- Every register row of the canonical caller contains its indexed operand.
X registers expose their low 64 bits; V registers preserve all 128 bits. -/
theorem nativeCanon_arg {L : LinkSys} {locs : List ArgLoc} {uses : List CV} {w : Arm.ArmState}
    {i : Nat} {r : Reg} {v : CV}
    (hnd : (locs.filterMap fun | .reg q => some q | .stack _ => none).Nodup)
    (hp : ∀ q ∈ (locs.filterMap fun | .reg q => some q | .stack _ => none), PlainReg q)
    (hr : (locs.filterMap fun | .reg q => some q | .stack _ => none)[i]? = some r)
    (hu : uses[i]? = some v) :
    regVal (nativeCanon L locs uses w) r = normVal r v := by
  have h := placeArgs_mixed_at _ _ (L.withImg w) hnd hp hr hu
  have hplain := hp r (List.mem_iff_getElem?.mpr ⟨i, hr⟩)
  rcases hplain with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩
  · simpa [nativeCanon, regVal, Arm.r_of_w_different
      (by simp : Arm.StateField.GPR (rnum n) ≠ .PC)] using h
  · simpa [nativeCanon, regVal, Arm.r_of_w_different
      (by simp : Arm.StateField.SFP (rnum n) ≠ .PC)] using h

/-- The canonical caller leaves outgoing stack bytes outside the code
image unchanged. -/
theorem nativeCanon_mem {L : LinkSys} {locs : List ArgLoc} {uses : List CV}
    {w : Arm.ArmState} {a : BitVec 64} (ha : ¬ L.Img a) :
    (nativeCanon L locs uses w).mem a = w.mem a := by
  rw [nativeCanon, Arm.ArmState.mem_w_eq_mem, placeArgs_mem, mem_withImg, ite_eq_right ha]

/-- Transfer a stack argument across the canonical caller overlay. Neither
register placement nor image installation can change the argument bytes. -/
theorem nativeCanon_stackArgAt {L : LinkSys} {locs : List ArgLoc} {uses : List CV}
    {w : Arm.ArmState} {v : Clif.Val} {off : Nat}
    (hp : ∀ r ∈ (locs.filterMap fun | .reg q => some q | .stack _ => none), PlainReg r)
    (hsp : Reg.x 31 ∉ (locs.filterMap fun | .reg q => some q | .stack _ => none))
    (hv : StackArgAt v off w)
    (himg : ∀ k < v.ty.bytes, ¬ L.Img (spv w + BitVec.ofNat 64 (off + k))) :
    StackArgAt v off (nativeCanon L locs uses w) := by
  have hs : spv (nativeCanon L locs uses w) = spv w := by
    have h := regVal_foldl_other (r := .x 31) (.inl ⟨31, by decide, rfl⟩)
      _ uses (L.withImg w) hp hsp
    apply setWidth128_inj
    simp only [regVal] at h
    rw [show rnum 31 = 31#5 from rfl] at h
    simpa only [nativeCanon, spv, placeArgs, r_withImg,
      Arm.r_of_w_different (by decide : Arm.StateField.GPR 31#5 ≠ .PC)] using h
  have hprog : (nativeCanon L locs uses w).program = w.program := by
    rw [nativeCanon, Arm.w_program, placeArgs_program, program_withImg]
  refine ⟨by simpa only [hs] using hv.fits, ?_, ?_⟩
  · intro k hk
    simpa only [CodeAddr, hs, hprog] using hv.noCode k hk
  · rw [hs, read_mem_bytes_congr (s := nativeCanon L locs uses w) (t := w)]
    · exact hv.bytes
    · intro k hk
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact nativeCanon_mem (himg k hk)

private theorem nativeCallRows_pins (locs : List ArgLoc) (args : List Clif.Val)
    (hlen : locs.length = args.length) :
    ((locs.zip args).filterMap fun (loc, v) =>
      match loc with | .reg r => some (r, v) | .stack _ => none).map Prod.fst =
      locs.filterMap (fun | .reg r => some r | .stack _ => none) := by
  induction locs generalizing args with
  | nil => rfl
  | cons loc locs ih =>
    cases args with
    | nil => simp at hlen
    | cons v args =>
      have he := ih args (by simpa using hlen)
      cases loc <;> simp [he]

/-- Turn checked operand and outgoing-stack rows into the callee's ABI
entry relation at the state used by the native linked interpreter. -/
theorem nativeCanon_argsIn {L : LinkSys} {sig : Clif.Signature} {args : List Clif.Val}
    {locs : List ArgLoc} {uses : List CV} {w : Arm.ArmState} {area : Nat}
    {ids bytes : List Nat} {ρ : Nat → CV}
    (hl : sigArgLocsWithQMem true sig = .ok (locs, area))
    (ht : args.map Clif.Val.ty = sig.params.map Clif.AbiParam.ty)
    (hsret : (sig.params.filter (·.purpose == .sret)).length ≤ 1)
    (hrows : let rows := (locs.zip args).filterMap fun (loc, v) =>
        match loc with | .reg r => some (r, v) | .stack _ => none
      rows.length = uses.length ∧ ∀ (i : Nat) (r : Reg) (v : Clif.Val) (u : CV),
        rows[i]? = some (r, v) → uses[i]? = some u →
        VHolds v u ∧ (∀ n, r = Reg.x n → v.ty.width ≤ 64))
    (hb : sig.params.mapM nativeQArgBytes = .ok bytes)
    (hbytesEq : bytes = args.map (fun v => v.ty.bytes))
    (hids : ids.length = args.length) (hfit : (spv w).toNat + area ≤ 2 ^ 64)
    (hvals : ∀ (i x : Nat) v, ids[i]? = some x → args[i]? = some v →
      VHolds v (ρ x) ∧ v.ty.width ≤ v.ty.bytes * 8)
    (hreads : ∀ e ∈ stackEnts ((locs.zip ids).zip bytes),
      Arm.read_mem_bytes e.2.2 (spv w + BitVec.ofNat 64 e.1) w = (ρ e.2.1).setWidth (e.2.2 * 8))
    (hstack : ∀ off v, (.stack off, v) ∈ locs.zip args → ∀ k < v.ty.bytes,
      ¬ CodeAddr w (spv w + BitVec.ofNat 64 (off + k)) ∧
      ¬ L.Img (spv w + BitVec.ofNat 64 (off + k))) :
    NativeQArgsIn sig args (nativeCanon L locs uses w) := by
  obtain ⟨bs, ls, a, hbytes, ha, hlen, hblen, _, hslots, hlocs⟩ :=
    nativeQStackLayoutB_sound (nativeQStackLayoutB_complete hl)
  obtain ⟨hls, harea⟩ := Prod.mk.inj (Except.ok.inj (ha.symm.trans hl))
  subst ls a
  have hbe := Except.ok.inj (hbytes.symm.trans hb)
  subst bs
  have hplace : paramLocs sig.params bytes = .ok (locs, area) := by
    simp only [sigArgLocsWithQMem, ite_true, hbytes, bind, Except.bind, nativeQParamLocs] at hl
    cases h : paramLocs sig.params bytes with
    | error msg => simp [h] at hl
    | ok pair =>
      obtain ⟨ls, a⟩ := pair
      by_cases hg : nativeQLayoutB sig bytes ls a = true
      · simpa [h, hg, bind, Except.bind, pure, Except.pure] using hl
      · simp [h, hg, throw, throwThe, MonadExceptOf.throw] at hl
  have hnd := (Spill.paramLocs_regsC hsret hblen hplace).1
  have hlen' : locs.length = args.length := by
    rw [hlen]
    simpa using (congrArg List.length ht).symm
  have hpin : ∀ r ∈ (locs.filterMap fun | .reg q => some q | .stack _ => none),
      nativeQArgLocB (.reg r) = true := by
    intro r hr
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp hr
    cases l with
    | stack _ => cases he
    | reg q =>
      cases he
      exact List.all_eq_true.mp hlocs _ hl
  have hp : ∀ r ∈ (locs.filterMap fun | .reg q => some q | .stack _ => none), PlainReg r := by
    intro r hr
    have h := hpin r hr
    cases r <;> simp [nativeQArgLocB] at h
    · exact .inl ⟨_, by omega, rfl⟩
    · exact .inr ⟨_, by omega, rfl⟩
  have hsp : Reg.x 31 ∉ (locs.filterMap fun | .reg q => some q | .stack _ => none) := by
    intro h
    have hx := hpin _ h
    simp [nativeQArgLocB] at hx
  apply nativeQArgsIn_of_call_rows hl ht hlen' _
    (fun off v hm => nativeCanon_stackArgAt hp hsp
      (nativeStackArgs_of_outgoing_reads hids hbytesEq hslots hfit hvals
        (fun off v hm k hk => (hstack off v hm k hk).1) hreads off v hm)
      (fun k hk => (hstack off v hm k hk).2))
  let rows := (locs.zip args).filterMap fun (loc, v) =>
    match loc with | .reg r => some (r, v) | .stack _ => none
  change AllHold (rows.map Prod.snd) (rows.map fun p => regVal (nativeCanon L locs uses w) p.1)
  refine ⟨by simp, ?_⟩
  intro j v x hv hx
  rw [List.getElem?_map] at hv hx
  cases hrow : rows[j]? with
  | none => simp [hrow] at hv
  | some row =>
    obtain ⟨r, val⟩ := row
    simp only [hrow, Option.map_some, Option.some.injEq] at hv hx
    subst v x
    have hj := (List.getElem?_eq_some_iff.mp hrow).1
    have hj' : j < uses.length := hrows.1 ▸ hj
    let u := uses[j]'hj'
    have hu : uses[j]? = some u := List.getElem?_eq_getElem hj'
    have hr : (locs.filterMap fun | .reg r => some r | .stack _ => none)[j]? = some r := by
      rw [← nativeCallRows_pins locs args hlen']
      change (rows.map Prod.fst)[j]? = some r
      rw [List.getElem?_map, hrow]
      rfl
    obtain ⟨hval, hw⟩ := hrows.2 j r val u hrow hu
    rw [nativeCanon_arg hnd hp hr hu]
    rcases hp r (List.mem_iff_getElem?.mpr ⟨j, hr⟩) with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩
    · unfold VHolds normVal lo64 at *
      rw [BitVec.setWidth_setWidth_of_le _ (show val.ty.width ≤ 128 by have := hw n rfl; omega),
        BitVec.setWidth_setWidth_of_le _ (hw n rfl)]
      exact hval
    · exact hval

/-- A successful atomic call to a linked symbol comes from the original
program running that callee, not from an arbitrary external result. -/
theorem nativeLinkedDirect_source_return {P : Clif.Program} {base : Clif.Env} {M : Nat}
    {fr : Clif.Frame} {mem resultMem : Clif.Mem} {fn : Clif.FnRef}
    {args : List Clif.ValueId} {vals : List Clif.Val} {ext : Clif.ExtFunc} {g : Clif.Function}
    (href : fr.func.extern? fn = some ext) (hg : P.func? ext.name = some g)
    (hout : instOutcome (Clif.linkEnvN P base M) P.bare fr mem (.call fn args) =
      .ok (vals, resultMem)) :
    ∃ inputs, fr.getMany args = .ok inputs ∧
      inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params ∧
      Clif.runWith base P ext.name inputs mem M = .returned vals resultMem ∧
      vals.map (·.ty) = Clif.AbiParam.tys ext.sig.returns := by
  obtain ⟨ext', inputs, callee, he, hargs, hty, henv, hret, houtTy⟩ := instOutcome_call_ok hout
  rw [href] at he
  cases he
  rw [Clif.linkEnvN_some hg] at henv
  cases henv
  exact ⟨inputs, hargs, hty, hret, houtTy⟩

/-- Interpret direct program calls with the existing linked machine runner
but with the mixed GPR/SIMD signature layout. The activation's call premises
are supplied by `ready`; this does not discharge them. -/
noncomputable def nativeDirectExt (L : LinkSys) (M : Nat) (base : ExtSem)
    (ready : Clif.Function → List CV → Arm.ArmState → Prop) : ExtSem := by
  classical
  exact { base with call := fun dest uses w => match dest with
    | none => base.call none uses w
    | some name => match L.P.func? name with
      | none => base.call (some name) uses w
      | some g => match sigArgLocsWithQMem true g.sig with
        | .error _ => none
        | .ok (locs, _) =>
          let t := L.pcall M g (nativeCanon L locs uses w)
          if ready g uses w ∧ Arm.r .ERR t = .None then
            (retRegsK g.sig.returns.length ((sigRets g.sig).map retClass)).map
              (fun regs => (regs.map (regVal t), t))
          else none }

theorem nativeDirectExt_call {L : LinkSys} {M : Nat} {base : ExtSem}
    {ready : Clif.Function → List CV → Arm.ArmState → Prop}
    {name : String} {g : Clif.Function} {uses : List CV} {w t : Arm.ArmState}
    {locs : List ArgLoc} {area : Nat}
    (hf : L.P.func? name = some g)
    (hl : sigArgLocsWithQMem true g.sig = .ok (locs, area))
    (ht : L.pcall M g (nativeCanon L locs uses w) = t)
    (hr : ready g uses w) (he : Arm.r .ERR t = .None) :
    (nativeDirectExt L M base ready).call (some name) uses w =
      (retRegsK g.sig.returns.length ((sigRets g.sig).map retClass)).map
        (fun regs => (regs.map (regVal t), t)) := by
  classical
  simp [nativeDirectExt, hf, hl, ht, hr, he]

/-- Connect the linked machine result to the VCode direct-call result
without treating the return pin values as an independent oracle. -/
theorem nativeDirectExt_refines_return {F Rd : BitVec 64 → Prop} {ctx : FnCtx}
    {L : LinkSys} {M : Nat} {base : ExtSem}
    {ready : Clif.Function → List CV → Arm.ArmState → Prop}
    {s t : Arm.ArmState} {name : String} {g : Clif.Function} {uses : List CV}
    {locs : List ArgLoc} {area : Nat} {us ds pins : List (Reg × Reg)}
    {vals shadow : List Clif.Val} {vc : VCode} {b k : Nat} {vb : VBlock}
    (hf : L.P.func? name = some g) (hl : sigArgLocsWithQMem true g.sig = .ok (locs, area))
    (ht : L.pcall M g (nativeCanon L locs uses s) = t)
    (hr : ready g uses s) (he : Arm.r .ERR t = .None)
    (hcheck : nativeReturnPinsB g.sig vc = true)
    (hb : vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some (.rets pins))
    (hlen : pins.length = (vals ++ shadow).length)
    (hout : ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
      ∃ reg pin, pins[i]? = some (reg, pin) ∧ VHolds v (regVal t pin))
    (hdefs : ds.length = vals.length) :
    ∃ outs, nativeQSem F Rd ctx (csem F ctx (nativeDirectExt L M base ready))
        (.call ⟨.sym name, us, ds⟩) uses s = some (outs, t, .next) ∧ AllHold vals outs :=
  nativeLinkedReturn_direct_sem hcheck hb hi (nativeDirectExt_call hf hl ht hr he) hlen hout hdefs

/-- Transfer a proved linked activation to the native call semantics using
the arguments and outcome of the original source callee. -/
theorem nativeDirectExt_refines_source_return {F Rd : BitVec 64 → Prop} {ctx : FnCtx}
    {L : LinkSys} {M N : Nat} {base : ExtSem}
    {ready : Clif.Function → List CV → Arm.ArmState → Prop} {MR : MemRelT}
    {s : Arm.ArmState} {fr : Clif.Frame} {mem resultMem : Clif.Mem}
    {fn : Clif.FnRef} {args : List Clif.ValueId} {ext : Clif.ExtFunc} {g : Clif.Function}
    {uses : List CV} {us ds : List (Reg × Reg)} {vals : List Clif.Val}
    {locs : List ArgLoc} {area : Nat} {vc : VCode}
    (href : fr.func.extern? fn = some ext) (hf : L.P.func? ext.name = some g)
    (hl : sigArgLocsWithQMem true g.sig = .ok (locs, area))
    (hout : instOutcome (Clif.linkEnvN L.P L.base N) L.P.bare fr mem (.call fn args) =
      .ok (vals, resultMem))
    (hcheck : nativeReturnPinsB g.sig vc = true) (hdefs : ds.length = ext.sig.returns.length)
    (hactivate : ∀ inputs, fr.getMany args = .ok inputs →
      inputs.map (·.ty) = Clif.AbiParam.tys ext.sig.params →
      Clif.runWith L.base L.P ext.name inputs mem N = .returned vals resultMem →
      let t := L.pcall M g (nativeCanon L locs uses s)
      ready g uses s ∧ Arm.r .ERR t = .None ∧ MR fr.slots resultMem t ∧
      ∃ (b k : Nat) (vb : VBlock) (pins : List (Reg × Reg)) (shadow : List Clif.Val),
        vc.blocks[b]? = some vb ∧ vb.insts[k]? = some (.rets pins) ∧
        pins.length = (vals ++ shadow).length ∧
        ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
          ∃ reg pin, pins[i]? = some (reg, pin) ∧ VHolds v (regVal t pin)) :
    let t := L.pcall M g (nativeCanon L locs uses s)
    vals.length = ext.sig.returns.length ∧
    ∃ outs, nativeQSem F Rd ctx (csem F ctx (nativeDirectExt L M base ready))
        (.call ⟨.sym ext.name, us, ds⟩) uses s = some (outs, t, .next) ∧
      AllHold vals outs ∧ MR fr.slots resultMem t := by
  obtain ⟨ins, hargs, hty, hrun, hret⟩ := nativeLinkedDirect_source_return href hf hout
  have hlen : vals.length = ext.sig.returns.length := by
    simpa [Clif.AbiParam.tys] using congrArg List.length hret
  obtain ⟨hr, he, hm, b, k, vb, pins, shadow, hb, hi, hpinLen, hpin⟩ := hactivate ins hargs hty hrun
  obtain ⟨outs, hcall, hholds⟩ := nativeDirectExt_refines_return hf hl rfl hr he hcheck hb hi hpinLen hpin
    (hdefs.trans hlen.symm) (F := F) (Rd := Rd) (ctx := ctx) (base := base) (us := us)
  exact ⟨hlen, outs, hcall, hholds, hm⟩

/-- Reuse the linked machine's entry projection for a native receipt. The
supplied binary is the function slice from the caller's image. -/
def NativeReceiptArtifact.linkArt {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) (base : BitVec 64) (actual : FnBin) : Art :=
  ⟨k, r.body.vcode, r.vc, rf, r.af, r.asm, actual, base⟩

private theorem read_mem_bytes_enterAt (a : Art) (s : Arm.ArmState) (n : Nat) (addr : BitVec 64) :
    Arm.read_mem_bytes n addr (enterAt a s) = Arm.read_mem_bytes n addr s := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp only [Arm.read_mem_bytes, Arm.read_mem, mem_enterAt, ih]

/-- Project a linked caller to the checked function's local program without
changing its incoming GPR, SIMD or stack values. The caller's memory must
contain the supplied words; merely installing a program in the model is
not evidence that its bytes occur in the image. -/
theorem NativeReceiptArtifact.linked_entry {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {base : BitVec 64} {actual : FnBin}
    (hmatch : NativeBinaryMatch actual r.bin) {caller : Arm.ArmState} {args : List Clif.Val}
    (hargs : NativeQArgsIn f.sig args caller)
    (hwords : ∀ i w, actual.words[i]? = some w →
      Arm.read_mem_bytes 4 (base + BitVec.ofNat 64 (4 * i)) caller = w)
    (hfit : base.toNat + 4 * actual.words.size ≤ 2 ^ 64)
    (herr : Arm.r .ERR caller = .None) (halign : (spv caller).toNat % 16 = 0)
    (hstackCode : ∀ off v, (.stack off, v) ∈ r.locs.zip args → ∀ i < v.ty.bytes,
      ¬ CodeAddr (enterAt (r.linkArt base actual) caller) (spv caller + BitVec.ofNat 64 (off + i))) :
    let s := enterAt (r.linkArt base actual) caller
    AbiCall actual base (Arm.r .PC caller + 4) s ∧
      AbiCall r.bin base (Arm.r .PC caller + 4) s ∧ NativeQArgsIn f.sig args s := by
  let a := r.linkArt base actual
  have he : AbiCall actual base (Arm.r .PC caller + 4) (enterAt a caller) := by
    refine ⟨program_enterAt a caller, ?_, pc_enterAt a caller, ?_, x30_enterAt a caller,
      ?_, hfit⟩
    · intro i w hi
      simpa only [read_mem_bytes_enterAt] using hwords i w hi
    · rwa [r_enterAt a caller (by decide) (by decide)]
    · rwa [spv_enterAt]
  refine ⟨he, hmatch.abiCall he, ?_⟩
  obtain ⟨locs, area, hl, hty, hlen, ha⟩ := hargs
  have hloc := (nativeEntryStaticB_sound r.entryOk).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hl.symm.trans hloc))
  obtain ⟨_, ls, bs, _, hl', _, _, _, _, hp⟩ :=
    nativeQStackLayoutB_sound (nativeQStackLayoutB_complete hl)
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl')
  refine ⟨r.locs, r.area, hl, hty, hlen, fun loc v hm => ?_⟩
  cases loc with
  | reg reg =>
    have hreg : reg.isArgReg = true := by
      have hpin := List.all_eq_true.mp hp _ (List.of_mem_zip hm).1
      cases reg <;> simp [nativeQArgLocB, Reg.isArgReg] at hpin ⊢ <;> omega
    change VHolds v (regVal (enterAt a caller) reg)
    rw [regVal_enterAt a caller hreg]
    exact ha _ _ hm
  | stack off =>
    have hv := ha (.stack off) v hm
    refine ⟨by simpa only [spv_enterAt] using hv.fits, ?_, ?_⟩
    · intro i hi
      rw [spv_enterAt]
      exact hstackCode off v hm i hi
    · simpa only [spv_enterAt, read_mem_bytes_enterAt] using hv.bytes

/-- For an out-of-code return address, the return established by the native
machine theorem is the one selected by `linkedCall`. Replay equality lets
the checked layout justify first return even for an external binary slice. -/
theorem NativeReceiptArtifact.linked_return {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {base : BitVec 64} {actual : FnBin}
    (hmatch : NativeBinaryMatch actual r.bin) {caller : Arm.ArmState}
    {X : ExtSem} {H : ArmHooks} {n : Nat}
    (hra : ∀ i < actual.words.size,
      Arm.r .PC caller + 4 ≠ base + BitVec.ofNat 64 (4 * i))
    (hret : RetOf (r.linkArt base actual) caller
      (runX (ArmStepX X H r.asm) n (enterAt (r.linkArt base actual) caller))) :
    let a := r.linkArt base actual
    linkedCall (ArmStepX X H r.asm) a caller =
      Arm.set_program (runX (ArmStepX X H r.asm) n (enterAt a caller)) caller.program := by
  let a := r.linkArt base actual
  obtain ⟨lm, hlm⟩ := FnAsm.layout_labelOffsets r.encoded
  refine linkedCall_first hret fun i hi hri => ?_
  have hprog : (runX (ArmStepX X H r.asm) i (enterAt a caller)).program = r.bin.program base := by
    have hp := hri.2.2.1
    change _ = actual.program base at hp
    simpa only [FnBin.program, hmatch.words] using hp
  have hpc : ∀ j < r.bin.words.size,
      Arm.r .PC (runX (ArmStepX X H r.asm) i (enterAt a caller)) ≠
        base + BitVec.ofNat 64 (4 * j) := by
    intro j hj
    rw [hri.1]
    exact hra j (by simpa only [hmatch.words] using hj)
  have hn := retStuck (a := r.linkArt base r.bin) (X := X) (H := H) r.encoded hlm hprog hpc
    (n - i - 1)
  change Arm.r .ERR (runX (ArmStepX X H r.asm) (n - i - 1 + 1)
    (runX (ArmStepX X H r.asm) i (enterAt a caller))) ≠ .None at hn
  rw [← runX_add, show i + (n - i - 1 + 1) = n by omega] at hn
  exact hn hret.2.1

/-- A returning original CLIF run determines the linked machine's native
call result on the supplied image slice. -/
theorem NativeReceiptArtifact.linked_refines_runWith {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {base : BitVec 64} {actual : FnBin}
    (hmatch : NativeBinaryMatch actual r.bin) {caller w₀ : Arm.ArmState}
    {X : ExtSem} {H : ArmHooks} {K : Nat} {G Y : BitVec 64 → Prop}
    {args vals : List Clif.Val} (hargs : NativeQArgsIn f.sig args caller)
    (hwords : ∀ i w, actual.words[i]? = some w →
      Arm.read_mem_bytes 4 (base + BitVec.ofNat 64 (4 * i)) caller = w)
    (hfit : base.toNat + 4 * actual.words.size ≤ 2 ^ 64)
    (herr : Arm.r .ERR caller = .None) (halign : (spv caller).toNat % 16 = 0)
    (hra : ∀ i < actual.words.size, Arm.r .PC caller + 4 ≠ base + BitVec.ofNat 64 (4 * i))
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {syms : String → Option Nat}
    (hsym : ∀ sym b, syms sym = some b → X.sym sym 0 = BitVec.ofNat 64 b)
    {name : String} {cm cm' resultMem : Clif.Mem} {fr : Clif.Frame} {fuel : Nat}
    (hfun : p.func? name = some f) (henter : Clif.enterFunc f args cm = .ok (fr, cm'))
    (hread : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      InitIn (fun a => ¬ Y a) u.mem)
    (hhidden : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      ∀ vs mem, Clif.step env p u = .done vs mem → ∃ shadow, u.frame.getMany (sretRet f) = .ok shadow)
    (hsource : Clif.runWith env p name args cm fuel = .returned vals resultMem)
    (hm : MR fr.slots cm' w₀) :
    let a := r.linkArt base actual
    let s := enterAt a caller
    let F := r.frameMask s K G
    (∀ off v, (.stack off, v) ∈ r.locs.zip args → ∀ i < v.ty.bytes,
      ¬ CodeAddr s (spv caller + BitVec.ofNat 64 (off + i))) →
    (∀ off v, (.stack off, v) ∈ r.locs.zip args → Avoids Y v.ty.bytes (spv caller + BitVec.ofNat 64 off)) →
    StackAvail K r.af s → (∀ a, G a → ¬ StackBelow (frameDrop r.af + K) (spv s) a) →
    (∀ a, F a → Y a) → BodyEntry r.af s w₀ →
    CalleeOkGP (fun _ => True) F K G s (CallAt r.asm base) X H r.vc.CallSite (fun _ _ => False) →
    (r.vc.hasTryCall = true → CalleeTryOkGP (fun _ => True) F K G s
      (CallAt r.asm base) X H r.vc.TrySite (fun _ _ => False)) →
    (r.vc.hasTls = true → TlsOk F K X H) →
    MRStable F MR → MemRelOk F r.af.slotBase syms f MR →
    ∃ (b k' : Nat) (vb : VBlock) (pins : List (Reg × Reg))
      (world : Arm.ArmState) (shadow : List Clif.Val) (final : Clif.State),
      let t := linkedCall (ArmStepX X H r.asm) a caller
      r.vc.blocks[b]? = some vb ∧ vb.insts[k']? = some (.rets pins) ∧
      pins.length = (vals ++ shadow).length ∧
      ArmRet (Arm.r .PC caller + 4) caller t ∧
      t.program = caller.program ∧ (∀ addr, ¬ F addr → t.mem addr = world.mem addr) ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field world) ∧
      (∀ addr, G addr → t.mem addr = caller.mem addr) ∧
      MR final.frame.slots final.mem world ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
        ∃ reg pin, pins[i]? = some (reg, pin) ∧ VHolds v (regVal t pin) := by
  intro a s F hstackCode hstackAvoid hroom hG hYF hbe hC hT hTls hMR hMRo
  obtain ⟨hentry, _, hlocal⟩ := r.linked_entry hmatch hargs hwords hfit herr halign hstackCode
  have havoid : ∀ off v, (.stack off, v) ∈ r.locs.zip args →
      Avoids Y v.ty.bytes (spv s + BitVec.ofNat 64 off) := by
    simpa only [s, spv_enterAt] using hstackAvoid
  obtain ⟨n, b, k', vb, pins, world, shadow, final, hb, hi, hlen, hpc, he, hsp, hfp, hsave, hmem,
      hprog, hwprog, hfields, hkeep, hw, hfree, hout⟩ :=
    r.refines_runWith hmatch hentry hroom hG hYF hbe hC hT hTls hsym hMR hMRo
      hfun henter hread hhidden hsource hlocal havoid hm
  have hactual : actual.program base = r.bin.program base := by
    simp only [FnBin.program, hmatch.words]
  have hret : RetOf a caller (runX (ArmStepX X H r.asm) n s) := by
    rw [runX_eq]
    exact ⟨hpc, he, (hprog.trans hwprog).trans hactual.symm, hsp.trans (spv_enterAt a caller)⟩
  have hcall : linkedCall (ArmStepX X H r.asm) a caller =
      Arm.set_program (runX (ArmStepX X H r.asm) n s) caller.program :=
    r.linked_return hmatch hra hret
  refine ⟨b, k', vb, pins, world, shadow, final, hb, hi, hlen, ?_⟩
  rw [hcall, runX_eq]
  refine ⟨nativeArmRet ?_ ?_ ?_ ?_ ?_, rfl, hmem, ?_, ?_, hw, hfree, ?_⟩
  · simpa only [r_set_program] using hpc
  · simpa only [r_set_program] using he
  · simpa only [spv, r_set_program] using hsp.trans (spv_enterAt a caller)
  · have hfpEntry : xreg 29 s = xreg 29 caller :=
      r_enterAt a caller (by decide) (by decide)
    simpa only [xreg, r_set_program] using hfp.trans hfpEntry
  · intro reg hreg
    have hentrySave : slotVal s reg = slotVal caller reg := by
      rcases calleeSaved_cases hreg with ⟨j, rfl, _, hj⟩ | ⟨j, rfl, _, _⟩
      · have hne : rnum j ≠ 30#5 := rnum_ne (by omega) (by decide) (by omega)
        exact r_enterAt a caller (by simp) (fun e => hne (Arm.StateField.GPR.inj e))
      · exact congrArg (BitVec.setWidth 64)
          (r_enterAt a caller (f := .SFP (rnum j)) (by simp) (by simp))
    have h := (hsave reg hreg).trans hentrySave
    cases reg <;> simpa only [slotVal, r_set_program] using h
  · simpa only [r_set_program] using hfields
  · intro addr ha
    exact (hkeep addr ha).trans (congrFun (mem_enterAt a caller) addr)
  · intro i v hv
    simpa only [regVal_set_program] using hout i v hv

end E2E
