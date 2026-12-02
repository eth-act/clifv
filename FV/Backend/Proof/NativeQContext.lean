import FV.Backend.Proof.IselContract
import FV.Backend.Proof.LowerSeq

namespace Backend.Proof

set_option autoImplicit false

private def nativeTypeOk (t : CTy) : Bool :=
  mCTys.any (fun u => decide (u = t)) || (t.isVector && t.bits == 128)

private theorem nativeTypeOk_sound {t : CTy} (h : nativeTypeOk t = true) : mCtxTy true t := by
  simp only [nativeTypeOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨u, hu, rfl⟩ | h
  · exact .inl hu
  · exact .inr h

private def nativeIntPosB (ctx : Ctx) (x : Nat) : Bool :=
  match ctx.valueType? x with
  | none => true
  | some t => eCTys.any fun u => decide (u = t)

private theorem nativeIntPosB_sound {ctx : Ctx} {x : Nat} (h : nativeIntPosB ctx x = true) :
    IntPos ctx x := by
  intro t ht
  simp only [nativeIntPosB, ht, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hu, rfl⟩ := h
  exact hu

private def nativeInfoB (ctx : Ctx) (info : IInfo) : Bool :=
  info.resTys.all nativeTypeOk &&
  match info.clif with
  | none => true
  | some i =>
    (match instData ctx.func i true with | .ok d => d == info.data | .error _ => false) &&
    (match i.resultTypes (fun r => (ctx.func.extern? r).map (·.sig)) (ctx.func.sigDecls.lookup ·) with
      | some ts => decide (info.resTys = ts.map CTy.ofClif ∧ info.results.length = ts.length)
      | none => false) &&
    (match memAddr? i with | some x => decide (ctx.valueType? x = some (.int 64)) | none => true) &&
    (intArgsCtx true i).all (nativeIntPosB ctx)

private def allIndex : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allIndex n p

private theorem atIndex {n i : Nat} {p : Nat → Bool} (h : allIndex n p = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allIndex, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    · exact ih h.2 (by omega)

private theorem arrayIndex {α : Type} {a : Array α} {i : Nat} {v : α} (h : a[i]? = some v) :
    i < a.size := by
  by_cases hi : i < a.size
  · exact hi
  · simp [hi] at h

/-- Validate the finite native typed-context invariant before consuming Q rule receipts.
This does not validate CFG dominance or certify a compiled function. -/
def nativeQCtxCheck (f : Clif.Function) (ctx : Ctx) : Bool :=
  decide (ctx.func = f ∧ ctx.slotOff = (slotLayout f.slots).1) &&
  allIndex ctx.insts.size (fun i => (ctx.insts[i]?).all (nativeInfoB ctx)) &&
  allIndex ctx.valTy.size (fun x => (ctx.valueType? x).all fun t =>
    nativeTypeOk t && decide (ctx.valueReg? x = some (.vreg x t.valClass))) &&
  allIndex ctx.valReg.size (fun x => (ctx.valueReg? x).all fun r =>
    decide (r = .vreg x (valClassOf ctx x))) &&
  allIndex ctx.valDef.size (fun x => (ctx.defInst? x).all fun d =>
    match ctx.insts[d]? with
    | some info => decide (x ∈ info.results) && info.clif.isSome
    | none => false)

/-- A successful check supplies every premise of the native class-aware context. -/
theorem nativeQCtxCheck_sound {f : Clif.Function} {ctx : Ctx} (h : nativeQCtxCheck f ctx = true) :
    CtxInvT f ctx true := by
  simp only [nativeQCtxCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hf, hslot⟩, hi⟩, ht⟩, hr⟩, hd⟩ := h
  have hinfo : ∀ {i : Nat} {info : IInfo}, ctx.insts[i]? = some info → nativeInfoB ctx info = true := by
    intro i info h
    simpa [h] using atIndex hi (arrayIndex h)
  have htype : ∀ {x t}, ctx.valueType? x = some t →
      mCtxTy true t ∧ ctx.valueReg? x = some (.vreg x t.valClass) := by
    intro x t hh
    have hbound : x < ctx.valTy.size := by
      by_cases hgood : x < ctx.valTy.size
      · exact hgood
      · simp [Ctx.valueType?, hgood] at hh
    have hrow := atIndex ht hbound
    simp only [hh, Option.all, Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact ⟨nativeTypeOk_sound hrow.1, hrow.2⟩
  have hdef : ∀ {x d}, ctx.defInst? x = some d →
      ∃ info, ctx.insts[d]? = some info ∧ x ∈ info.results ∧ info.clif.isSome = true := by
    intro x d hxd
    have hbound : x < ctx.valDef.size := by
      by_cases hgood : x < ctx.valDef.size
      · exact hgood
      · simp [Ctx.defInst?, hgood] at hxd
    have hrow := atIndex hd hbound
    simp only [hxd, Option.all] at hrow
    cases hdi : ctx.insts[d]? with
    | none => simp [hdi] at hrow
    | some info =>
      simp only [hdi, Bool.and_eq_true, decide_eq_true_eq] at hrow
      exact ⟨info, rfl, hrow.1, hrow.2⟩
  have hfields : ∀ {j : Nat} {info : IInfo} {i : Clif.Inst},
      ctx.insts[j]? = some info → info.clif = some i →
      instData f i true = .ok info.data ∧
      (∃ ts, i.resultTypes (fun r => (f.extern? r).map (·.sig)) (f.sigDecls.lookup ·) = some ts ∧
        info.resTys = ts.map CTy.ofClif ∧ info.results.length = ts.length) ∧
      (∀ x, memAddr? i = some x → ctx.valueType? x = some (.int 64)) ∧
      (∀ x ∈ intArgsCtx true i, IntPos ctx x) := by
    intro j info i hj hcl
    have hb := hinfo hj
    simp only [nativeInfoB, hcl, Bool.and_eq_true, hf] at hb
    obtain ⟨_, ⟨⟨hc, hts⟩, ha⟩, hx⟩ := hb
    refine ⟨?_, ?_, ?_, fun x hx' => nativeIntPosB_sound (List.all_eq_true.mp hx _ hx')⟩
    · cases hdata : instData f i true with
      | error e => simp [hdata] at hc
      | ok d => simpa [hdata] using hc
    · cases hres : i.resultTypes (fun r => (f.extern? r).map (·.sig)) (f.sigDecls.lookup ·) with
      | none => simp [hres] at hts
      | some ts =>
        simp [hres] at hts
        exact ⟨ts, rfl, hts.1, hts.2⟩
    · intro x hm
      simpa [hm] using ha
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, hslot, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ hi hc => (hfields hi hc).1
  · exact fun _ _ _ hi hc => (hfields hi hc).2.1
  · intro x r hxr
    have hbound : x < ctx.valReg.size := by
      by_cases hgood : x < ctx.valReg.size
      · exact hgood
      · simp [Ctx.valueReg?, hgood] at hxr
    simpa [hxr] using atIndex hr hbound
  · exact fun _ _ hx => (htype hx).2
  · intro x d hx
    obtain ⟨info, hi, hm, _⟩ := hdef hx
    exact ⟨info, hi, hm⟩
  · intro x d info hx hi
    obtain ⟨_, hi', _, hc⟩ := hdef hx
    rw [hi] at hi'
    cases hi'
    exact hc
  · intro j info hj t hm
    have hb := hinfo hj
    apply nativeTypeOk_sound
    simp only [nativeInfoB, Bool.and_eq_true] at hb
    exact List.all_eq_true.mp hb.1 t hm
  · exact fun _ _ hx => (htype hx).1
  · exact fun _ _ _ x hi hc ha => (hfields hi hc).2.2.1 x ha
  · exact fun _ _ _ hi hc => (hfields hi hc).2.2.2

/-- A native entry prefix is checked against the function's actual ABI layout.
Exact block and signature parameter types prevent `zip` from hiding arguments. -/
def nativeQEntryPrefix (f : Clif.Function) (ctx : Ctx) (rename : Reg → Reg) :
    Except String (List MInst) := do
  let some b := f.blocks.head? | throw "native entry block missing"
  if b.params.map Prod.snd != f.sig.params.map Clif.AbiParam.ty then
    throw "native entry parameter types disagree with signature"
  let bytes ← f.sig.params.mapM nativeQArgBytes
  let (locs, _) ← nativeQParamLocs f.sig bytes
  let mut pins := #[]
  let mut loads := #[]
  for (((v, _), loc), n) in (b.params.zip locs).zip bytes do
    let some r := ctx.valueReg? v | throw "native entry parameter register missing"
    match loc with
    | .reg p => pins := pins.push (rename r, p)
    | .stack off =>
      let am := AMode.fpOffset (16 + off)
      let load := if n == 16 then .load .fpuLoad128 r am trustedFlags else stackArgLoad r n am
      loads := loads.push (load.mapRegs rename)
  return .args pins.toList :: loads.toList

/-- Reject a missing or shortened prefix, even when it is an initial segment
of the ABI-derived sequence. -/
def nativeQEntryCheck (f : Clif.Function) (ctx : Ctx) (rename : Reg → Reg) (vc : VCode) : Bool :=
  match nativeQEntryPrefix f ctx rename, vc.blocks[0]? with
  | .ok p, some b => decide (b.insts.toList.take p.length = p)
  | _, _ => false

theorem nativeQEntryCheck_sound {f : Clif.Function} {ctx : Ctx} {rename : Reg → Reg} {vc : VCode}
    (h : nativeQEntryCheck f ctx rename vc = true) :
    ∃ p b, nativeQEntryPrefix f ctx rename = .ok p ∧
      vc.blocks[0]? = some b ∧ b.insts.toList.take p.length = p := by
  unfold nativeQEntryCheck at h
  split at h
  · rename_i p b hp hb
    exact ⟨p, b, hp, hb, of_decide_eq_true h⟩
  · cases h

/-- A successful run of the checked entry prefix takes the actual VCode from
its entry to the first instruction after argument setup. -/
theorem nativeQEntryCheck_steps {f : Clif.Function} {ctx : Ctx} {rename : Reg → Reg} {vc : VCode}
    {V W : Type} {sem : ISem V W} {ρ ρ' : Nat → V} {w w' : W} {ms : List MInst}
    (h : nativeQEntryCheck f ctx rename vc = true)
    (hp : nativeQEntryPrefix f ctx rename = .ok ms)
    (hbody : ms.length < (vc.blocks[0]?.map (·.insts.size)).getD 0)
    (hrun : seqRun sem ms ρ w = some (.fall ρ' w')) :
    Star (VStep vc sem) (.run ⟨0, 0, ρ, w⟩) (.run ⟨0, ms.length, ρ', w'⟩) := by
  obtain ⟨p, b, hp', hb, he⟩ := nativeQEntryCheck_sound h
  rw [hp] at hp'
  have hpm := Except.ok.inj hp'
  subst p
  have hs : Driver.SegAt b 0 ms := by
    intro k hk
    have hget := congrArg (fun xs : List MInst => xs[k]?) he
    simpa [List.getElem?_take, hk, List.getElem?_eq_getElem] using hget
  simpa using Driver.seqRun_fall_star hb hs (by simpa [hb] using hbody) hrun

end Backend.Proof
