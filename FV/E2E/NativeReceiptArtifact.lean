import FV.E2E.NativeReceiptMachine

namespace E2E

open Backend Backend.Proof

/-- Native lowering, ABI checks and preparation, retained across the allocator boundary. -/
structure PreparedNativeReceipt (f : Clif.Function) where
  body : NativeCheckedBody f
  dests : List Nat
  locs : List ArgLoc
  area : Nat
  pins : List (Reg × Reg)
  ctxOk : nativeQCtxCheck f body.ctx = true
  bodyReady : nativeBodyReadyB body = true
  bodyDefs : nativeBodyDefsB body = true
  entryOk : nativeEntryStaticB f body.ctx
    (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) body.vcode
    locs area dests pins = true
  destsFixed : dests.all (fun d =>
    nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d) = true
  cfgOk : nativeProjectedCFGB body (nativeProjectedAvailability body) = true
  layoutOk : nativeProjectedLayoutB body
    (1 + (nativeStackCode dests locs (f.sig.params.map Clif.AbiParam.ty)).length) = true
  noEntry : nativeProjectedNoEntryB f = true
  vc : VCode
  prepOk : Driver.prepCheck body.vcode vc = true
  exactOk : nativeExactOpsB vc = true

/-- Static evidence tied to one original function, one allocation, and the
exact binary produced by the normal emitter. -/
structure NativeReceiptArtifact (f : Clif.Function) (k : Nat) (rf : RFunc)
    extends PreparedNativeReceipt f where
  allocOk : checkAlloc vc rf = .ok ()
  af : AFunc
  lowered : lowerRFunc vc rf = .ok af
  formsOk : formsCoveredNativeQB ⟨k, af.slotBase⟩ vc = true
  asm : FnAsm
  emitted : emitFunc k af = .ok asm
  bin : FnBin
  encoded : asm.layout = .ok bin

private def requireNative (b : Bool) (err : String) : Except String (PLift (b = true)) :=
  if h : b = true then .ok ⟨h⟩ else .error err

/-- Validate original lowering and ABI entry before allocating its prepared code. -/
def prepareNativeReceipt (f : Clif.Function) : Except String (PreparedNativeReceipt f) := do
  let body ← lowerNativeCheckedBody f
  let (locs, area) ← sigArgLocsWithQMem true f.sig
  let some entry := f.blocks.head? | throw "native SIMD entry block missing"
  let dests := entry.params.map Prod.fst
  let tys := f.sig.params.map Clif.AbiParam.ty
  let pins := nativeRegisterPins dests locs tys
  let rename := lowerFunction.resolve body.state.alias (body.state.alias.size + 1)
  let ⟨hctx⟩ ← requireNative (nativeQCtxCheck f body.ctx) "native SIMD source context rejected"
  let ⟨hready⟩ ← requireNative (nativeBodyReadyB body) "native SIMD instruction receipt rejected"
  let ⟨hdefs⟩ ← requireNative (nativeBodyDefsB body) "native SIMD definition receipt rejected"
  let ⟨he⟩ ← requireNative (nativeEntryStaticB f body.ctx rename body.vcode locs area dests pins)
    "native SIMD ABI entry receipt rejected"
  let ⟨hfixed⟩ ← requireNative (dests.all fun d =>
      nativeResolvedNum body.state.alias (body.state.alias.size + 1) d == d)
    "native SIMD entry destination was renamed"
  let ⟨hcfg⟩ ← requireNative (nativeProjectedCFGB body (nativeProjectedAvailability body))
    "native SIMD projected control flow rejected"
  let ⟨hl⟩ ← requireNative (nativeProjectedLayoutB body (1 + (nativeStackCode dests locs tys).length))
    "native SIMD projected layout rejected"
  let ⟨hn⟩ ← requireNative (nativeProjectedNoEntryB f) "native SIMD control flow re-enters the entry block"
  let vc ← prepare body.vcode
  let ⟨hp⟩ ← requireNative (Driver.prepCheck body.vcode vc) "native SIMD preparation receipt rejected"
  let ⟨hx⟩ ← requireNative (nativeExactOpsB vc) "native SIMD prepared instruction has havoc or clobbers"
  pure ⟨body, dests, locs, area, pins, hctx, hready, hdefs, he, hfixed, hcfg, hl, hn, vc, hp, hx⟩

/-- Check the allocation against the exact prepared code and emit the recorded artifact. -/
def PreparedNativeReceipt.emit {f : Clif.Function} (r : PreparedNativeReceipt f)
    (k : Nat) (rf : RFunc) : Except String (NativeReceiptArtifact f k rf) := do
  let vc := r.vc
  let checked : PLift (checkAlloc vc rf = .ok ()) ← match h : checkAlloc vc rf with
    | .error e => throw e
    | .ok () => pure ⟨h⟩
  let a : {af // lowerRFunc vc rf = .ok af} ← match h : lowerRFunc vc rf with
    | .error e => throw e
    | .ok af => pure ⟨af, h⟩
  let ⟨hf⟩ ← requireNative (formsCoveredNativeQB ⟨k, a.1.slotBase⟩ vc)
    "native SIMD prepared form coverage rejected"
  let s : {asm // emitFunc k a.1 = .ok asm} ← match h : emitFunc k a.1 with
    | .error e => throw e
    | .ok asm => pure ⟨asm, h⟩
  let b : {bin // s.1.layout = .ok bin} ← match h : s.1.layout with
    | .error e => throw e
    | .ok bin => pure ⟨bin, h⟩
  pure ⟨r, checked.down, a.1, a.2, hf, s.1, s.2, b.1, b.2⟩

/-- Contract for replay against an externally supplied function artifact.
The instruction list in `FnBin` is a decoded view, not input to execution. -/
structure NativeBinaryMatch (actual checked : FnBin) : Prop where
  name : actual.name = checked.name
  words : actual.words = checked.words
  relocs : actual.relocs = checked.relocs
  traps : actual.traps = checked.traps

/-- Check an artifact supplied by the production pipeline against the
receipt's exact words and metadata, without re-encoding either one. -/
def NativeReceiptArtifact.checkBinary {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) (actual : FnBin) :
    Except String (PLift (NativeBinaryMatch actual r.bin)) := do
  let ⟨hn⟩ ← requireNative (decide (actual.name = r.bin.name)) "native SIMD artifact name differs"
  let ⟨hw⟩ ← requireNative (decide (actual.words = r.bin.words)) "native SIMD artifact words differ"
  let ⟨hr⟩ ← requireNative (decide (actual.relocs = r.bin.relocs)) "native SIMD artifact relocations differ"
  let ⟨ht⟩ ← requireNative (decide (actual.traps = r.bin.traps)) "native SIMD artifact trap metadata differs"
  pure ⟨⟨of_decide_eq_true hn, of_decide_eq_true hw, of_decide_eq_true hr, of_decide_eq_true ht⟩⟩

/-- ABI installation depends on the words actually installed, not the
encoder's list of model instructions. -/
theorem NativeBinaryMatch.abiCall {actual checked : FnBin} (h : NativeBinaryMatch actual checked)
    {base ra : BitVec 64} {s : Arm.ArmState} (he : AbiCall actual base ra s) :
    AbiCall checked base ra s := by
  refine ⟨?_, ?_, he.pc, he.err, he.lr, he.spAligned, ?_⟩
  · simpa only [FnBin.program, h.words] using he.program
  · intro k w hk
    exact he.code k w (by rwa [h.words])
  · simpa only [h.words] using he.fits

/-- The checked layout index agrees with the schedule for typed runtime arguments. -/
theorem NativeReceiptArtifact.projectedLayout {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {F : BitVec 64 → Prop} {args : List Clif.Val}
    {w : Arm.ArmState} (hargs : NativeQArgsAtEntry F f.sig args w) :
    nativeProjectedLayoutB r.body (1 + (nativeStackSchedule r.dests r.locs args).length) = true := by
  obtain ⟨_, _, _, hty, _, _⟩ := hargs
  have he := congrArg List.length (nativeStackSchedule_code r.dests r.locs args)
  rw [List.length_map, hty] at he
  rw [he]
  exact r.layoutOk

/-- The machine activation for the exact binary retained by the receipt. -/
def NativeReceiptArtifact.activation {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) (lm : Std.HashMap Lbl Nat) (ps : PState)
    (base : BitVec 64) (entry : Arm.ArmState) (X : ExtSem) (H : ArmHooks)
    (K : Nat) (G : BitVec 64 → Prop) : RL :=
  ⟨r.vc, rf, r.af, r.asm, r.bin, lm, base, entry, X, H, ps, K, G, fun _ _ => False⟩

/-- Checked allocation, emission, and encoding supply all static
activation premises. Entry installation and stack separation remain
runtime obligations. -/
theorem NativeReceiptArtifact.activation_wf {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {base ra : BitVec 64} {entry : Arm.ArmState}
    (X : ExtSem) (H : ArmHooks) {K : Nat} {G : BitVec 64 → Prop}
    (hent : AbiCall r.bin base ra entry) (hstack : StackAvail K r.af entry)
    (hG : ∀ a, G a → ¬ StackBelow (frameDrop r.af + K) (spv entry) a) :
    ∃ lm ps, (r.activation lm ps base entry X H K G).Wf := by
  obtain ⟨lm, hlm⟩ := FnAsm.layout_labelOffsets r.encoded
  obtain ⟨plan, hplan, _, hk⟩ := emitFunc_ok r.emitted
  refine ⟨lm, plan.ps, allocChecked_of_checkAlloc r.allocOk, AllocAF.of_lowerRFunc r.lowered,
    ?_, r.encoded, hlm, ?_, hstack, ?_, hent.program, hG, noLeaf_of_lowerRFunc r.lowered⟩
  · change emitFunc r.asm.k r.af = .ok r.asm
    rw [hk]
    exact r.emitted
  · change 4 * r.bin.words.size ≤ _
    have := hent.fits
    omega
  · refine ⟨plan, ?_, rfl⟩
    change emitPlan r.asm.k r.af = .ok plan
    rw [hk]
    exact hplan

/-- Addresses excluded from the abstract body world for this artifact. -/
def NativeReceiptArtifact.frameMask {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) (entry : Arm.ArmState) (K : Nat)
    (G : BitVec 64 → Prop) : BitVec 64 → Prop :=
  let fr := RAFrame.compute r.vc rf
  frameWG K fr.intBase fr.size r.af G entry

/-- A checked artifact realizes returns of its original CLIF function on
the machine whose installed entry binary is that artifact. Source layout
and prepared-code premises come from the receipt, not the caller. -/
theorem NativeReceiptArtifact.refines_runWith {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {base ra : BitVec 64} {entry w₀ : Arm.ArmState}
    {X : ExtSem} {H : ArmHooks} {K : Nat} {G Y : BitVec 64 → Prop}
    {actual : FnBin} (hmatch : NativeBinaryMatch actual r.bin)
    (hinstalled : AbiCall actual base ra entry) (hroom : StackAvail K r.af entry)
    (hG : ∀ a, G a → ¬ StackBelow (frameDrop r.af + K) (spv entry) a)
    (hYF : ∀ a, r.frameMask entry K G a → Y a)
    (hbe : BodyEntry r.af entry w₀)
    (hC : CalleeOkGP (fun _ => True) (r.frameMask entry K G) K G entry
      (CallAt r.asm base) X H r.vc.CallSite (fun _ _ => False))
    (hT : r.vc.hasTryCall = true → CalleeTryOkGP (fun _ => True) (r.frameMask entry K G) K G entry
      (CallAt r.asm base) X H r.vc.TrySite (fun _ _ => False))
    (hTls : r.vc.hasTls = true → TlsOk (r.frameMask entry K G) K X H)
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {syms : String → Option Nat}
    (hsym : ∀ sym b, syms sym = some b → X.sym sym 0 = BitVec.ofNat 64 b)
    (hMR : MRStable (r.frameMask entry K G) MR)
    (hMRo : MemRelOk (r.frameMask entry K G) r.af.slotBase syms f MR)
    {name : String} {args vals : List Clif.Val} {cm cm' resultMem : Clif.Mem}
    {fr : Clif.Frame} {fuel : Nat}
    (hfun : p.func? name = some f) (henter : Clif.enterFunc f args cm = .ok (fr, cm'))
    (hread : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      InitIn (fun a => ¬ Y a) u.mem)
    (hhidden : ∀ u, Star (fun s t => Clif.step env p s = .next t) ⟨fr, [], cm'⟩ u →
      ∀ vs mem, Clif.step env p u = .done vs mem → ∃ shadow, u.frame.getMany (sretRet f) = .ok shadow)
    (hsource : Clif.runWith env p name args cm fuel = .returned vals resultMem)
    (hargs : NativeQArgsIn f.sig args entry)
    (hStackAvoid : ∀ off v, (.stack off, v) ∈ r.locs.zip args →
      Avoids Y v.ty.bytes (spv entry + BitVec.ofNat 64 off))
    (hm : MR fr.slots cm' w₀) :
    ∃ (n b k' : Nat) (vb : VBlock) (pins : List (Reg × Reg))
      (world : Arm.ArmState) (shadow : List Clif.Val) (final : Clif.State),
      let t := iterN (ArmStepX X H r.asm) n entry
      r.vc.blocks[b]? = some vb ∧ vb.insts[k']? = some (.rets pins) ∧
      pins.length = (vals ++ shadow).length ∧
      Arm.r .PC t = ra ∧ Arm.r .ERR t = .None ∧ spv t = spv entry ∧ xreg 29 t = xreg 29 entry ∧
      (∀ reg ∈ calleeSaved, slotVal t reg = slotVal entry reg) ∧
      (∀ addr, ¬ r.frameMask entry K G addr → t.mem addr = world.mem addr) ∧ t.program = world.program ∧
      world.program = r.bin.program base ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field world) ∧
      (∀ addr, G addr → t.mem addr = entry.mem addr) ∧
      MR final.frame.slots final.mem world ∧ resultMem = (final.mem.free (final.frame.slots.map (·.2))).leave ∧
      ∀ (i : Nat) v, (vals ++ shadow)[i]? = some v →
        ∃ reg pin, pins[i]? = some (reg, pin) ∧ VHolds v (regVal t pin) := by
  have hent := hmatch.abiCall hinstalled
  obtain ⟨lm, ps, hwf⟩ := r.activation_wf X H hent hroom hG
  obtain ⟨_, _, _, hk⟩ := emitFunc_ok r.emitted
  have hbody := hbe.w (r.frameMask entry K G) (A := r.vc.EntryArg)
    (fun reg ⟨_, _, hvb, hi, _, hv⟩ => ((ctlCheck_args hwf.alloc.ok.2.2 hvb hi).2.2 _ hv).2)
  have hframe := lowerRFunc_frame r.lowered
  have hloc := (nativeEntryStaticB_sound r.entryOk).1
  have hargsBody : NativeQArgsAtEntry (r.frameMask entry K G) f.sig args w₀ :=
    nativeQArgsAtEntry_of_body_avoids (nativeQStackLayoutB_complete hloc) hloc hargs hbe hroom hframe
      (fun off v hv i hi hf => hStackAvoid off v hv i hi (hYF _ hf))
  have hstack (q : NativeStackArg) (v : Clif.Val) (hv : (q, v) ∈ nativeStackSchedule r.dests r.locs args)
      (hb : q.bytes = 16) : ∀ i < 16, ¬ Y (q.addr w₀ + BitVec.ofNat 64 i) := by
    have ha := nativeStackSchedule_caller_avoids hbe hframe hStackAvoid hv
    simpa only [Avoids, hb] using ha
  have hcov : formsCoveredNativeQB (r.activation lm ps base entry X H K G).ctx r.vc = true := by
    change formsCoveredNativeQB ⟨r.asm.k, r.af.slotBase⟩ r.vc = true
    rw [hk]
    exact r.formsOk
  obtain ⟨n, b, k', vb, pins, world, shadow, final, hb, hi, hlen, _, h⟩ :=
    r.body.machine_refines_runWith hwf hYF (fun _ _ => trivial) trivial hC hT hTls hcov hent hbody
      rfl hsym hMR r.ctxOk hMRo r.bodyReady r.bodyDefs r.prepOk (allocChecked_of_checkAlloc r.allocOk)
      r.exactOk hfun henter r.entryOk r.destsFixed r.cfgOk (r.projectedLayout hargsBody) r.noEntry
      hread hhidden hsource hargsBody hstack hm
  exact ⟨n, b, k', vb, pins, world, shadow, final, hb, hi, hlen, h⟩

end E2E
