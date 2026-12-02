import FV.E2E.NativeReceiptRun
import FV.E2E.NativeQDispatch
import FV.Backend.Proof.RefinesCSem
import FV.E2E.RegLevelDriverSem
import FV.E2E.GuardedFP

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
    (hcov : formsCoveredNativeQB R.ctx R.vc = true)
    {ra : BitVec 64} (hent : AbiCall R.fb R.base ra R.s0) {w₀ : Arm.ArmState}
    (hbe : BodyEntryW R.F R.vc.EntryArg R.af R.s0 w₀)
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function}
    {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hgv : R.gv = fun _ _ => False)
    (hsym : ∀ sym b, syms sym = some b → R.X.sym sym 0 = BitVec.ofNat 64 b)
    (hMR : MRStable R.F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk R.F R.ctx.slotBase syms f MR)
    (hready : nativeBodyReadyB body = true) (hdefs : nativeBodyDefsB body = true)
    (hp : Driver.prepCheck body.vcode R.vc = true) (ha : AllocChecked R.vc R.rf)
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
      (∀ r ∈ calleeSaved, slotVal t r = slotVal R.s0 r) ∧
      (∀ addr, ¬ R.F addr → t.mem addr = world.mem addr) ∧ t.program = world.program ∧
      world.program = R.fb.program R.base ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field world) ∧
      (∀ addr, R.G addr → t.mem addr = R.s0.mem addr) ∧
      MR final.frame.slots final.mem world ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
        ∃ r pin, retPins[i]? = some (r, pin) ∧ VHolds v (regVal t pin) := by
  have hsem : R.sem = csem R.F R.ctx R.X := by
    unfold RL.sem
    rw [hgv, csemV_bot]
  have hbase : Refines R.F R.sem := hsem.symm ▸ refines_csem R.F R.ctx R.X
  have hdsem : Driver.DriverSem R.sem := hsem.symm ▸ driverSem_csem R.F R.ctx R.X
  have hM : MemRefines R.F R.ctx.slotBase syms R.sem :=
    hsem.symm ▸ memRefines_csem R.F R.ctx R.X rfl hsym
  have hFP : MemRefinesFP (fun _ => True) R.F R.ctx.slotBase R.sem :=
    hsem.symm ▸ memRefinesFP_csem (fun _ => True) R.F R.ctx R.X rfl
  have hr : ∀ pins us w, nativeQSem R.F (fun a => ¬ Y a) R.ctx R.sem (.rets pins) us w = some ([], w, .ret) :=
    fun _ _ _ => rfl
  obtain ⟨n₀, j, ps, ht₀, hq₀, hentry⟩ := nativeReceipt_init_witness hR hent hbe
  let file := locVal R.fr (iterN R.step n₀ R.s0)
  let sem := nativeQSem R.F (fun a => ¬ Y a) R.ctx R.sem
  obtain ⟨ρ, rel, hSim, hinit, hsaves⟩ := allocChecked_sound R.vc R.rf sem ckeep ha file w₀
  obtain ⟨outs, world, shadow, final, hrun, hw, hf, hlen, hv⟩ :=
    body.refines_runWith hbase hdsem hMR hM hFP hctx hMRo hready hdefs hr hfun henter
      hcheck hfixed hcfg hlayout hnoEntry hread hhidden hsource ρ w₀ hargs hstack hm
  obtain ⟨_, _, hprep⟩ := nativePreparedReturn hdsem hp hr hrun
  obtain ⟨last, hprefix, hstep⟩ := native_star_last hprep (by intro h; cases h)
  have he : sem = withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS (fun _ _ => True)) :=
    nativeReceipt_sem_eq_of_frame (fun _ => trivial)
  change IsSimulation R.vc R.rf sem ckeep rel at hSim
  rw [he] at hSim
  change Star (VStep R.vc sem) _ _ at hprefix
  change VStep R.vc sem _ _ at hstep
  rw [he] at hprefix hstep
  have hpN : ∀ n, P (iterN R.step n R.s0) := by
    intro n
    induction n with
    | zero => exact hP
    | succ n ih =>
      rw [iterN_add]
      exact hPstep _ ih
  have hsave : ∀ m, rel (.ret outs m world) (.ret outs world) →
      ∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (regVal R.s0 r) :=
    fun _ h r hr => (hsaves h r hr).trans (congrArg (ckeep r) (hentry r hr))
  cases last with
  | ret _ _ => cases hstep
  | halt _ => cases hstep
  | run last =>
    obtain ⟨n, b, k, vb, retPins, hb, hi, hplen, ht, hpc, herr, hsp, hfp,
        hsave, hmem, hprog, hwprog, hfields, hkeep, hval⟩ :=
      realizes_nativeQ_checked_return hR (fun _ _ => True) (fun _ => trivial) hent hSim
        (realizes_nativeQ_forward hR (fun _ _ => True) hYF hPstep hC hT hTls
          ((formsCoveredNativeQB_iff _ _).mp hcov) (fun _ => trivial))
        hprefix hstep hsave hinit (hpN n₀) hq₀ (RL.leafRegs hR ht₀)
    have ht' := trace_add (T := R.GoodX) ht₀ ht
    refine ⟨n₀ + n, b, k, vb, retPins, world, shadow, final, hb, hi, hplen.trans hlen, ht', ?_⟩
    rw [iterN_add]
    refine ⟨hpc, herr, hsp, hfp, hsave, hmem, hprog, hwprog, hfields, hkeep, hw, hf, ?_⟩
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
