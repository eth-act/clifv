import FV.E2E.NativeReceiptRun
import FV.E2E.NativeQDispatch

namespace E2E

open Backend Backend.Proof

/-- A returning original CLIF execution is realized by the concrete native
machine activation. Admission, allocation and reachable machine premises
are explicit; the source and machine traces are conclusions. -/
theorem NativeCheckedBody.machine_refines_runWith {R : RL} (hR : R.Wf)
    {Y : BitVec 64 → Prop} (hYF : ∀ a, R.F a → Y a)
    {P : Arm.ArmState → Prop} (hPstep : ∀ s, P s → P (R.step s)) (hP : P R.s0)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc)
    {ra : BitVec 64} (hent : AbiCall R.fb R.base ra R.s0) {w₀ : Arm.ArmState}
    (hbe : BodyEntryW R.F R.vc.EntryArg R.af R.s0 w₀)
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines R.F R.sem) (hdsem : Driver.DriverSem R.sem) (hMR : MRStable R.F MR)
    (hM : MemRefines R.F R.ctx.slotBase syms R.sem)
    (hFP : MemRefinesFP (fun _ => True) R.F R.ctx.slotBase R.sem)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk R.F R.ctx.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (hdefs : nativeBodyDefsB body = true)
    (hp : Driver.prepCheck body.vcode R.vc = true) (ha : AllocChecked R.vc R.rf)
    (hops : ∀ file c, Star (MStep R.vc (nativeQSem R.F (fun a => ¬ Y a) R.ctx R.sem) ckeep R.rf)
      (MConf.init R.rf file w₀) c →
      ∀ b k a its m w vb i, c = .run ⟨b, .op k a :: its, m, w⟩ →
        R.vc.blocks[b]? = some vb → vb.insts[k]? = some i →
        (∀ ctl, havocFrom i ctl = none) ∧ i.clobbers = [])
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
    (hread : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      InitIn (fun a => ¬ Y a) u.mem)
    (hhidden : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      ∀ vs mem, Clif.step env p u = .done vs mem → ∃ shadow, u.frame.getMany (sretRet f) = .ok shadow)
    (hsource : Clif.runWith env p name args cm fuel = .returned vals resultMem)
    (hargs : NativeQArgsAtEntry R.F f.sig args w₀)
    (hstack : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, ¬ Y (q.addr w₀ + BitVec.ofNat 64 k))
    (hm : MR fr.slots cm' w₀) :
    ∃ (n b k : Nat) (vb : VBlock) (retPins : List (Reg × Reg))
      (world : Arm.ArmState) (shadow : List Clif.Val) (final : Clif.State),
      let t := iterN R.step n R.s0
      R.vc.blocks[b]? = some vb ∧ vb.insts[k]? = some (.rets retPins) ∧
      retPins.length = (vals ++ shadow).length ∧
      (∀ i < n, R.GoodX (iterN R.step i R.s0)) ∧
      Arm.r .PC t = ra ∧ Arm.r .ERR t = .None ∧ spv t = spv R.s0 ∧ xreg 29 t = xreg 29 R.s0 ∧
      (∀ r ∈ R.af.saves, slotVal t r = slotVal R.s0 r) ∧
      (∀ addr, ¬ R.F addr → t.mem addr = world.mem addr) ∧ t.program = world.program ∧
      MR final.frame.slots final.mem world ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
        ∃ r pin, retPins[i]? = some (r, pin) ∧ VHolds v (regVal t pin) := by
  let post := fun (outs : List CV) (world : Arm.ArmState) =>
    ∃ (shadow : List Clif.Val) (final : Clif.State),
      MR final.frame.slots final.mem world ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      outs.length = (vals ++ shadow).length ∧
      ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v → ∃ a, outs[i]? = some a ∧ VHolds v a
  have hr : ∀ pins us w, nativeQSem R.F (fun a => ¬ Y a) R.ctx R.sem (.rets pins) us w = some ([], w, .ret) :=
    fun _ _ _ => rfl
  obtain ⟨n, b, k, vb, retPins, outs, world, hb, hi, hplen, hpost, ht, hpc, herr, hsp, hfp, hsave, hmem, hprog, hval⟩ :=
    realizes_entry_receipt_returnNativeQ hR (fun _ _ => True) hYF (fun _ => trivial)
      hC hT hTls hcov hPstep hP hent (Post := post) hbe
      (fun file => by
        obtain ⟨outs, m', world, shadow, final, hrun, _, hmem, hfree, hlen, hout⟩ :=
          body.allocated_refines_runWith hbase hdsem hMR hM hFP hctx hMRo hready hdefs hr hp ha
            hfun henter hcheck hfixed hcfg hlayout hnoEntry hread hhidden hsource file w₀ hargs hstack hm
        exact ⟨outs, m', world, hrun, shadow, final, hmem, hfree, hlen, hout⟩)
      (fun file c hrun b k a its m w vb i he hb hi => by
        obtain ⟨hno, hcl⟩ := hops file c hrun b k a its m w vb i he hb hi
        exact ⟨hno, hcl, fun _ => trivial⟩)
  obtain ⟨shadow, final, hw, hf, hlen, hv⟩ := hpost
  refine ⟨n, b, k, vb, retPins, world, shadow, final, hb, hi, hplen.trans hlen, ht, hpc, herr, hsp, hfp,
    hsave, hmem, hprog, hw, hf, ?_⟩
  intro i v hsrc
  have hi' : i < retPins.length := by
    rw [hplen, hlen]
    exact (List.getElem?_eq_some_iff.mp hsrc).choose
  cases hpair : retPins[i] with
  | mk r pin =>
    have hpin : retPins[i]? = some (r, pin) := by
      rw [List.getElem?_eq_getElem hi', hpair]
    obtain ⟨a, ha, hva⟩ := hv i v hsrc
    exact ⟨r, pin, hpin, (hval i r pin a hpin ha).symm ▸ hva⟩

end E2E
