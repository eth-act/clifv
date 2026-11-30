import FV.Backend.Proof.ShapeSI
import FV.Backend.Proof.DriverCheckCM
import FV.Backend.Proof.LowerContractTC
import FV.Backend.Proof.LowerContractT
import FV.Backend.Proof.FmaNegYFreeCtx

/-!
# The typed shape with masked float `call_indirect`s (#419 slice B)

`LowerShapeTCSM S`: `LowerShapeTCSI S` (`ShapeSI.lean`) for the contexts `lowerFunction` lowers
in (`buildCtxL`): a statement's slot holds its CLIF instruction or is a masked float
`call_indirect` (`MaskedInfo`: no CLIF instruction, the data `floatCallIndData`, the statement's
result types), and in place of `LowerShapeTCSI.hctx` (`buildCtx` succeeds, false on such a
context) the context facts the simulation took from `buildCtx`, under the scope conditions they
were taken with (`storesTyped`, `fmaFree`, `termIntPos`, `calleeIntPos`).

* `LowerShapeTCSI.toM`: every `LowerShapeTCSI` is one (the facts from `buildCtx`:
  `storesTyped_of_buildCtx`, `fmaNegYFree_of_buildCtx`, `termIntPos_of_functionETCF`,
  `calleeIntPos_of_functionETCF`);
* `lowerShapeTCSM_of_okM`: the masked validator's shape check `shapeOkTFM` and context check
  `ctxFactsOkM` give one.

`LowerShapeTCSI` is unchanged.
-/

namespace Backend.Proof.Driver

open Backend Backend.Proof

/-- **A masked float `call_indirect` slot** (`buildCtxM`, `maskedOk`): no CLIF instruction, the
data `floatCallIndData` gives the statement's instruction, the instruction's result types. -/
def MaskedInfo (f : Clif.Function) (inst : Clif.Inst) (info : IInfo) : Prop :=
  info.clif = none ∧ floatCallIndData f inst = some info.data ∧
    ∃ tys, inst.resultTypes (fun r => (f.extern? r).map (·.sig)) (f.sigDecls.lookup ·) = some tys ∧
      info.resTys = tys.map CTy.ofClif

section
variable (S : InstScope) (f : Clif.Function) (vc : VCode) (ctx : Ctx) (st0 : LState)
  (R : Reg → Reg) (gn : Nat → Nat) (bl : List BLow)

/-- **`LowerShapeTCSI` over `lowerFunction`'s contexts with masked float `call_indirect`s**
(#419 slice B). -/
structure LowerShapeTCSM : Prop where
  ctxInvT : CtxInvT f ctx
  scope : S.P ctx
  /-- the float `store`s store float-typed values (`storesTyped_of_buildCtx`) -/
  storesTyped : Compile.storeTypedB f = true → StoresTyped ctx
  /-- no `fma`'s second operand is an `fneg`'s result (`fmaNegYFree_of_buildCtx`) -/
  fmaFree : Compile.fmaNegYFree f = true → FmaNegYFree ctx
  /-- the integer-position operands of the terminators other than the `try_call`s and
  `try_call_indirect`s (`termIntPos_of_functionETCF`) -/
  termIntPos : Compile.functionETCF f = true → ∀ B ∈ f.blocks,
    (∀ fn args et, B.term ≠ .tryCall fn args et) →
    (∀ c args et, B.term ≠ .tryCallIndirect c args et) → TermIntPos ctx B.term
  /-- the callee of a `try_call_indirect` (`calleeIntPos_of_functionETCF`) -/
  calleeIntPos : Compile.functionETCF f = true → ∀ B ∈ f.blocks, ∀ c args et,
    B.term = .tryCallIndirect c args et → IntPos ctx c
  ren : VRenaming R gn
  temps : ∀ n, st0.nextVreg ≤ n → gn n = n
  params : ∀ B ∈ f.blocks, ∀ p ∈ B.params, gn p.1 = p.1
  len : bl.length = f.blocks.length
  size : f.blocks.length ≤ vc.blocks.size
  valsBelow : ∀ x r, ctx.valueReg? x = some r → x < st0.nextVreg
  labels : ∀ l (vb : VBlock), vc.blocks[l]? = some vb → vb.label = l
  fresh : st0.nextVreg ≤ f.freshValue
  tslot : ∀ (bi : Nat) (B : Clif.Block) (L : BLow), f.blocks[bi]? = some B → bl[bi]? = some L →
    ctx.insts[L.start + B.body.length]? = some (⟨.op .unit, [], [], none⟩ : IInfo)
  blk : ∀ bi B L, f.blocks[bi]? = some B → bl[bi]? = some L →
    ∃ vb, vc.blocks[bi]? = some vb ∧
    L.sl.length = B.body.length ∧
    (∀ j stm sl, B.body[j]? = some stm → L.sl[j]? = some sl →
      (∃ info, ctx.insts[L.start + j]? = some info ∧
        (info.clif = some stm.inst ∨ MaskedInfo f stm.inst info) ∧
        info.results = stm.results) ∧
      sl.st.emitted = #[] ∧ st0.nextVreg ≤ sl.st.nextVreg ∧
      (∃ tr, runTerm ctx "lower" [.inst (L.start + j)] sl.st = .ok (some (.regsVec sl.rss), sl.st', tr)) ∧
      (∀ (k : Nat) r out cls, stm.results[k]? = some r → sl.rss[k]? = some [.vreg out cls] →
        gn r = gn out)) ∧
    L.tst.emitted = #[] ∧ st0.nextVreg ≤ L.tst.nextVreg ∧
    (B.term.isTry = false → L.tl = none ∧ termData (abiTerm f B.term) = .ok L.data ∧
      ∃ out tr, runTerm (termCtx ctx (L.start + B.body.length) L.data)
        (termCall B.term (L.start + B.body.length) L.targets).1
        (termCall B.term (L.start + B.body.length) L.targets).2 L.tst = .ok (some out, L.tst', tr)) ∧
    (∀ et, IsTryWith B.term et → ∃ T, L.tl = some T ∧
      tryCallDataL f ctx B.term = .ok L.data ∧ exnTableOpndC f et = .ok (T.sig, T.items) ∧
      tryRegsOfC T.sig L.tst = some (T.regs, T.st1) ∧ tryInfoOf T.sig T.items L.targets = some T.info ∧
      ∃ out tr, runTerm (tryCtx ctx (L.start + B.body.length) L.data T.regs) "lower_branch"
        [.inst (L.start + B.body.length), .labels L.targets] { T.st1 with emitted := #[] } =
        .ok (some out, L.tst', tr)) ∧
    vb.insts.toList = preT f ctx R bi ++ ((List.range B.body.length).map (segT f ctx R bl bi)).flatten ++
      tseg R bl bi ∧
    tseg R bl bi ≠ [] ∧
    vb.params = (if bi = 0 then #[] else (B.params.map fun p => vregOf ctx p.1).toArray) ∧
    vb.branchArgs = (match B.term with
      | .jump bc => (bc.args.map fun a => R (vregOf ctx a)).toArray
      | _ => #[]) ∧
    (match B.term with
      | .jump bc => ∃ tl, blockIdx? f bc.block = some tl ∧ L.targets = [tl]
      | .tryCall _ _ et | .tryCallIndirect _ _ et => L.targets.length = et.dests.length ∧
        ∃ tl tlab T eb, blockIdx? f et.normal.block = some tl ∧ L.targets.getLast? = some tlab ∧
          L.tl = some T ∧ vc.blocks[tlab]? = some eb ∧ eb.insts = #[.jump tl] ∧ eb.params = #[] ∧
          eb.branchArgs = (et.normal.args.map (normArgRegT ctx R T.regs.1)).toArray ∧
          ∀ a ∈ et.normal.args, match a with
            | .val _ => True
            | .ret i => i < T.sig.returns.length
            | .exn _ => False
      | _ => L.targets.length = (dests B.term).length ∧
        ∀ (k : Nat) bc tlab, (dests B.term)[k]? = some bc → L.targets[k]? = some tlab →
          ∃ tl, blockIdx? f bc.block = some tl ∧
            (bc.args = [] → tlab = tl) ∧
            (bc.args ≠ [] → ∃ eb, vc.blocks[tlab]? = some eb ∧ eb.insts = #[.jump tl] ∧
              eb.params = #[] ∧ eb.branchArgs = (bc.args.map fun a => R (vregOf ctx a)).toArray))

end

/-- **Every `LowerShapeTCSI` is a `LowerShapeTCSM`**: its context is `buildCtx`'s, which gives
the context facts (`storesTyped_of_buildCtx`, `fmaNegYFree_of_buildCtx`,
`termIntPos_of_functionETCF`, `calleeIntPos_of_functionETCF`). -/
theorem LowerShapeTCSI.toM {S : InstScope} {f : Clif.Function} {vc : VCode} {ctx : Ctx}
    {st0 : LState} {R : Reg → Reg} {gn : Nat → Nat} {bl : List BLow}
    (h : LowerShapeTCSI S f vc ctx st0 R gn bl) : LowerShapeTCSM S f vc ctx st0 R gn bl := by
  obtain ⟨ranges, hb⟩ := h.hctx
  refine ⟨h.ctxInvT, h.scope, fun hT => storesTyped_of_buildCtx hT hb,
    fun hT => fmaNegYFree_of_buildCtx hT hb h.ctxInvT,
    fun hT B hB hnt hni => termIntPos_of_functionETCF hT hb hB hnt
      (fun c args et he => absurd he (hni c args et)),
    fun hT B hB c args et he => calleeIntPos_of_functionETCF hT hb hB he,
    h.ren, h.temps, h.params, h.len, h.size, h.valsBelow, h.labels, h.fresh, h.tslot,
    fun bi B L hB hL => ?_⟩
  obtain ⟨vb, h1, h2, h3, h4⟩ := h.blk bi B L hB hL
  refine ⟨vb, h1, h2, fun j stm sl hj hsl => ?_, h4⟩
  obtain ⟨⟨info, hi, hc, hr⟩, h5⟩ := h3 j stm sl hj hsl
  exact ⟨⟨info, hi, .inl hc, hr⟩, h5⟩

/-! ## Soundness of the masked validator's checks -/

theorem maskedOk_sound {f : Clif.Function} {info : IInfo} {stm : Clif.Stmt}
    (h : maskedOk f info stm = true) : MaskedInfo f stm.inst info := by
  simp only [maskedOk, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i tys htys
    exact ⟨tys, htys, of_decide_eq_true h3⟩
  · cases h3

theorem stmtOkM_sound {f : Clif.Function} {ctx : Ctx} {st0 : LState} {gn : Nat → Nat} {ii : Nat}
    {stm : Clif.Stmt} {sl : SLow} (h : stmtOkM f ctx st0 gn ii stm sl = true) :
    (∃ info, ctx.insts[ii]? = some info ∧
      (info.clif = some stm.inst ∨ MaskedInfo f stm.inst info) ∧ info.results = stm.results) ∧
    sl.st.emitted = #[] ∧ st0.nextVreg ≤ sl.st.nextVreg ∧
    (∀ (k : Nat) r out cls, stm.results[k]? = some r → sl.rss[k]? = some [.vreg out cls] →
      gn r = gn out) := by
  simp only [stmtOkM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, he⟩, hle⟩, hal⟩ := h
  refine ⟨?_, by simpa using he, hle, ?_⟩
  · split at hi
    · rename_i info hinfo
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hi
      exact ⟨info, hinfo, hi.1.imp id maskedOk_sound, hi.2⟩
    · cases hi
  · intro k r out cls hr hrs
    have hz : (stm.results.zip sl.rss)[k]? = some (r, [.vreg out cls]) := by
      rw [List.getElem?_zip_eq_some]; exact ⟨hr, hrs⟩
    have := List.all_eq_true.mp hal _ (List.mem_of_getElem? hz)
    simpa using this

/-- **The masked context checks are sound** (`ctxFactsOkM`). -/
theorem ctxFactsOkM_sound {f : Clif.Function} {ctx : Ctx} (h : ctxFactsOkM f ctx = true) :
    StoresTyped ctx ∧ FmaNegYFree ctx ∧
    (∀ B ∈ f.blocks, (∀ fn args et, B.term ≠ .tryCall fn args et) →
      (∀ c args et, B.term ≠ .tryCallIndirect c args et) → TermIntPos ctx B.term) ∧
    (∀ B ∈ f.blocks, ∀ c args et, B.term = .tryCallIndirect c args et → IntPos ctx c) := by
  simp only [ctxFactsOkM, Bool.and_eq_true] at h
  obtain ⟨hi, hb⟩ := h
  have hmem : ∀ {ii : Nat} {info : IInfo}, ctx.insts[ii]? = some info → info ∈ ctx.insts.toList :=
    fun hii => by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hii
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ii info inst hii hc op ty fl x q off hinst hf t ht
    have := List.all_eq_true.mp hi info (hmem hii)
    simp only [hc, hinst, hf, Bool.not_true, Bool.false_or, ht] at this
    exact tyIn_sound this
  · intro ii info ty x y z hii hc ty' w hd
    have := List.all_eq_true.mp hi info (hmem hii)
    simp [hc, hd] at this
  · intro B hB hnt hni x hx t ht
    have := List.all_eq_true.mp hb B hB
    split at this
    · rename_i fn args et he; exact absurd he (hnt fn args et)
    · rename_i c args et he; exact absurd he (hni c args et)
    · rename_i hn1 hn2
      exact intPosOk_sound (List.all_eq_true.mp this x hx) t ht
  · intro B hB c args et he t ht
    have := List.all_eq_true.mp hb B hB
    rw [he] at this
    exact intPosOk_sound this t ht

/-- **Soundness of the masked validator's shape check**: `shapeOkTFM` and `ctxFactsOkM` on the
recorded lowering `lowBlocksCI` give `LowerShapeTCSM InstScope.tflo` (as
`lowerShapeTCSI_of_okF`). -/
theorem lowerShapeTCSM_of_okM {f : Clif.Function} {vc : VCode} {ctx : Ctx}
    {st0 : LState} {bl : List BLow} {gn : Nat → Nat}
    (hl : lowBlocksCI f ctx (stmtCall ctx) (termCallF ctx) (tryCallF ctx) 0 f.blocks st0
      f.blocks.length = some bl)
    (hgn : ∀ n, st0.nextVreg ≤ n → gn n = n) (hs : shapeOkTFM f vc ctx st0 gn bl = true)
    (hcf : ctxFactsOkM f ctx = true) :
    LowerShapeTCSM InstScope.tflo f vc ctx st0 (renOf gn) gn bl := by
  obtain ⟨-, hlb⟩ := lowBlocksCI_spec hl
  obtain ⟨hst, hfn, htp, hcp⟩ := ctxFactsOkM_sound hcf
  simp only [shapeOkTFM, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hctx, hsc⟩, hvb⟩, hpar⟩, hlen⟩, hsize⟩, hlab⟩, hblk⟩, hfresh⟩ := hs
  have hblk' : ∀ bi B L, f.blocks[bi]? = some B → bl[bi]? = some L →
      blockOkTM f vc ctx st0 (renOf gn) gn bl bi B L = true := by
    intro bi B L hB hL
    have := all_range hblk (lt_of_getElem? hB)
    simpa [hB, hL] using this
  refine ⟨ctxOkT_sound hctx, instScopeOkFLO_sound hsc, fun _ => hst, fun _ => hfn,
    fun _ => htp, fun _ => hcp, renOf_vrenaming gn, hgn, ?_, hlen, hsize, ?_, ?_, hfresh, ?_, ?_⟩
  · intro B hB p hp
    have := List.all_eq_true.mp (List.all_eq_true.mp hpar B hB) p hp
    simpa using this
  · intro x r hx
    have : x < ctx.valReg.size := lt_valReg hx
    omega
  · intro l vb hvb
    have := all_range hlab (Array.getElem?_eq_some_iff.mp hvb).1
    simpa [hvb] using this
  · intro bi B L hB hL
    have h := hblk' bi B L hB hL
    unfold blockOkTM at h
    split at h
    · cases h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h' := h.2
      split at h'
      · rename_i info hinfo
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at h'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
        rw [hinfo]
        cases info
        simp_all
      · cases h'
  · intro bi B L hB hL
    obtain ⟨hsl, hsj, htemp0, nl0, nl', hterm⟩ := hlb bi B L hB hL
    obtain ⟨hnt, hty⟩ := lowTermCI_spec hterm
    have h := hblk' bi B L hB hL
    unfold blockOkTM at h
    split at h
    · cases h
    · rename_i vb hvb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hst'⟩, htemp⟩, hle⟩, hcode⟩, htne⟩, hpars⟩, hbargs⟩, hsucc⟩, -⟩ := h
      refine ⟨vb, hvb, hsl, ?_, by simpa using htemp, hle, fun hnt' => ?_, fun et ht => ?_,
        hcode, by simpa using htne, hpars, hbargs, succOkT_sound hsucc⟩
      rotate_left
      · obtain ⟨h1, h2, out, tr, h3⟩ := hnt hnt'
        exact ⟨h1, h2, out, tr, h3⟩
      · obtain ⟨T, h1, h2, h3, -, h5, h6, out, tr, h7⟩ := hty et ht
        exact ⟨T, h1, h2, h3, h5, h6, out, tr, h7⟩
      intro j stm sl hj hslj
      have := all_range hst' (lt_of_getElem? hj)
      rw [hj, hslj] at this
      obtain ⟨h1, h2, h3, h4⟩ := stmtOkM_sound this
      exact ⟨h1, h2, h3, hsj j sl hslj, h4⟩

end Backend.Proof.Driver
