import FV.E2E.LinkOkTRI

/-! # The typed link checks over the externs a function invokes (#1086)

The link checks of `LinkSys.OkTRI` (`LinkOkTRI`): `linkChksTSR` (`LinkSiteTCR`) with
* `outFitsIWithB`: the `outFits` check for the program functions `g` calls directly
  (`calledNames`: its `call`/`try_call` declarations, `LinkCheck.calledRefs`), or for every one it
  declares when `g` has an indirect call (`indFreeB g = false`) (`outFitsIWithB_sound`);
* `indBCI`: `indBC` admitting a function with stack-passed parameters when every indirect-call
  signature of `g` with its parameter types has its parameter purposes (so the same locations,
  `locsOf_of_tys_purposes`; `indSigBI`, `indBCI_sound`);
* `indOutFitsB`: the stack-passed arguments of `g`'s indirect calls fit its outgoing area
  (`indOutFitsB_sound`);
* `linkChksTSRI`, and its indexed form `linkChksWithTSXRI` (`linkChksWithTSXRI_of`).
-/

namespace E2E.LinkCheck
open Backend Backend.Proof

set_option autoImplicit false

/-- The names of the declarations `g` calls directly (`call`, `try_call`). -/
def calledNames (g : Clif.Function) : List String :=
  (calledRefs g).filterMap fun fn => (g.extern? fn).map (·.name)

theorem mem_calledNames {g : Clif.Function} {n : String} :
    n ∈ calledNames g ↔ CallsN g n := by
  simp only [calledNames, List.mem_filterMap, Option.map_eq_some_iff, CallsN]

/-- **The `outFits` check over the invoked externs**: every declaration of `g` naming a
function of `P` (`F`) that `g` calls directly, or every one when `g` has an indirect call, has
its stack-passed parameters in an outgoing area of `ib` bytes. -/
def outFitsIWithB (F : String → Option Clif.Function) (g : Clif.Function) (ib : Nat) : Bool :=
  let cn := calledNames g
  let ind := indFreeB g
  g.externs.all fun e => !(F e.2.name).isSome || (ind && !decide (e.2.name ∈ cn)) ||
    outFitsB e.2.sig ib

theorem outFitsIWithB_sound {F : String → Option Clif.Function} {g : Clif.Function} {ib : Nat}
    (h : outFitsIWithB F g ib = true) :
    ∀ e ∈ g.externs, (F e.2.name).isSome = true → (CallsN g e.2.name ∨ ¬ Clif.IndFree g) →
      outFitsB e.2.sig ib = true := by
  intro e he hs hinv
  simp only [outFitsIWithB, List.all_eq_true] at h
  have := h e he
  simp only [hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at this
  rcases this with ⟨hi, hc⟩ | hf
  · exfalso
    rcases hinv with hcn | hnf
    · exact hc (mem_calledNames.2 hcn)
    · exact hnf (indFreeB_sound hi)
  · exact hf

/-- Equal parameter types and purposes give equal argument locations. -/
theorem locsOf_of_tys_purposes {d t : Clif.Signature}
    (h1 : Clif.AbiParam.tys d.params = Clif.AbiParam.tys t.params)
    (h2 : Clif.AbiParam.purposes d.params = Clif.AbiParam.purposes t.params) :
    locsOf d = locsOf t := by
  have hd : sigArgLocs d = sigArgLocs t := by
    rw [← sigArgLocs_stripExt d, ← sigArgLocs_stripExt t, map_stripExt_eq h1 h2]
  unfold locsOf
  rw [hd]

/-- **The indirect-call bound on a function of signature `t`** (`indBCI`): at most 8 register
parameters (`indSigB8`), or every signature of `sigs` with `t`'s parameter types has its
parameter purposes (the call puts the arguments where `t` expects them). -/
def indSigBI (sigs : List Clif.Signature) (t : Clif.Signature) : Bool :=
  match sigParamBytes t with
  | .ok b => decide (b.length ≤ 8) ||
      sigs.all fun s => !decide (Clif.AbiParam.tys t.params = Clif.AbiParam.tys s.params) ||
        decide (Clif.AbiParam.purposes s.params = Clif.AbiParam.purposes t.params)
  | .error _ => false

theorem indSigBI_sound {sigs : List Clif.Signature} {t : Clif.Signature}
    (h : indSigBI sigs t = true) :
    ∃ bytes, sigParamBytes t = .ok bytes ∧ (bytes.length ≤ 8 ∨
      ∀ s ∈ sigs, Clif.AbiParam.tys t.params = Clif.AbiParam.tys s.params → locsOf s = locsOf t) := by
  unfold indSigBI at h
  cases hb : sigParamBytes t with
  | error e => rw [hb] at h; cases h
  | ok b =>
    rw [hb] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    refine ⟨b, rfl, h.imp id fun hall s hs ht => ?_⟩
    rcases hall s hs with hn | hp
    · exact absurd ht hn
    · exact locsOf_of_tys_purposes ht.symm hp

/-- **`indBC` with stack-passed parameters at the call sites' locations**: the functions of `P`
that `g` may enter through an address with a signature one of its indirect calls matches, or
that `g` declares with one's parameter types, pass `indSigBI`. -/
def indBCI (P : Clif.Program) (S : String → Option Nat) (g : Clif.Function) : Bool :=
  indFreeB g || P.funcs.all fun h => !(mayB S g h.name && indSigB g h) || indSigBI (indSigs g) h.sig

theorem indBCI_sound {P : Clif.Program} {S : String → Option Nat} {g : Clif.Function}
    (h : indBCI P S g = true) (hnf : ¬ Clif.IndFree g) :
    ∀ h' ∈ P.funcs, mayB S g h'.name = true →
      ((∃ sig ∈ indSigs g, LinkSys.IndSigMatch sig h') ∨
        (DeclN g h'.name ∧ ∃ sig ∈ indSigs g, LinkSys.IndTyMatch sig h')) →
      ∃ bytes, sigParamBytes h'.sig = .ok bytes ∧ (bytes.length ≤ 8 ∨
        ∀ sig ∈ indSigs g, LinkSys.IndTyMatch sig h' → locsOf sig = locsOf h'.sig) := by
  simp only [indBCI, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h2
  · exact absurd (indFreeB_sound h) hnf
  intro h' hh hd hm
  have hany : indSigB g h' = true := by
    simp only [indSigB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    rcases hm with ⟨sig, hs, hm⟩ | ⟨hdn, sig, hs, hm⟩
    · exact .inl ⟨sig, hs, hm⟩
    · exact .inr ⟨declB_of hdn, sig, hs, hm⟩
  have h2' := h2 h' hh
  rw [hd, hany] at h2'
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.false_eq_true, false_or] at h2'
  exact indSigBI_sound h2'

/-- **The stack-passed arguments of `g`'s indirect calls fit an outgoing area of `ib` bytes.** -/
def indOutFitsB (g : Clif.Function) (ib : Nat) : Bool :=
  (indSigs g).all fun s => outFitsB s ib

theorem indOutFitsB_sound {g : Clif.Function} {ib : Nat} (h : indOutFitsB g ib = true) :
    ∀ sig ∈ indSigs g, ∀ (i off : Nat) (p : Clif.AbiParam),
      (locsOf sig)[i]? = some (.stack off) → sig.params[i]? = some p → off + p.ty.bytes ≤ ib :=
  fun sig hs _ _ _ hl hp => outFitsB_sound (List.all_eq_true.1 h sig hs) hl hp

/-- **The link checks of `LinkSys.OkTRI`**: `linkChksTSR` with `outFits` over the invoked
externs (`outFitsIWithB`), `indBCI` for `indScope/indSig`, and `indOutFitsB`. -/
def linkChksTSRI (I : LinkInput) (P : Clif.Program) (T : List (Clif.Function × Art))
    (g : Clif.Function) (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  let fr := RAFrame.compute a.vcp a.rf
  [("outFits", outFitsIWithB P.func? g fr.intBase),
   ("calleeFrame/slotFits",
     !calleeB P (fun n => I.syms.lookup n) g || ((!g.slots.isEmpty || fr.size == a.af.frameSize - clobberBytes a.af.saves) && slotFitsB g a)),
   ("callRegs/blrShape", allInsts a.vcp (siteB (siteOkCR P g))),
   ("declSig", g.externs.all fun e => match P.func? e.2.name with
      | some h => decide (e.2.sig = h.sig)
      | none => true),
   ("raCall/raBlr", raCallB T g a),
   ("indScope/indSig", indBCI P (fun n => I.syms.lookup n) g),
   ("retCls", retClsB g),
   ("indOutFits", indOutFitsB g fr.intBase)]

/-- **`indBCI` through the indices of `P`** (`linkChksWithTSXRI_of`): the functions `g` declares
(`M1`) and the candidate signatures `S3` of the others (as `indFastC`). -/
def indFastCI (ind : Bool) (q : Clif.Function → Bool) (M1 : List Clif.Function)
    (S3 : List Clif.Signature) (b : Clif.Signature → Bool) : Bool :=
  ind || (M1.all q && S3.all b)

/-- **`linkChksTSRI` with the program's scans indexed** (`linkChksWithTSXRI_of`). -/
def linkChksWithTSXRI (C : LinkCtx) (X : LinkIdx)
    (SI : Std.HashMap (List Clif.Ty) (List Clif.Signature)) (g : Clif.Function)
    (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  let fr := RAFrame.compute a.vcp a.rf
  let Ds := declSet g
  let sigs := indSigs g
  let ind := indFreeB g
  let D := fun n => Ds.contains n
  let M1 := g.externs.flatMap fun e => X.byName.getD e.2.name []
  let cs := if ind then [] else sigCands SI sigs
  let S3 := cs.filter (indSigMatchSig sigs)
  (((linkChksWithTSXR C X SI g r).set 0 ("outFits", outFitsIWithB C.F g fr.intBase)).set 5
    ("indScope/indSig", indFastCI ind (fun h => !(mayWithB C.S ind D h.name && indSigWithB D sigs h) ||
      indSigBI sigs h.sig) M1 S3 (indSigBI sigs))) ++
    [("indOutFits", indOutFitsB g fr.intBase)]

theorem indFastCI_eq (P : Clif.Program) (E : List RaEnt) (S : String → Option Nat)
    (g : Clif.Function) :
    indFastCI (indFreeB g) (fun h => !(mayWithB S (indFreeB g) (fun n => (declSet g).contains n)
        h.name && indSigWithB (fun n => (declSet g).contains n) (indSigs g) h) ||
        indSigBI (indSigs g) h.sig)
      (g.externs.flatMap fun e => (LinkIdx.of P E).byName.getD e.2.name [])
      ((if indFreeB g = true then [] else sigCands (sigIdx P S) (indSigs g)).filter
        (indSigMatchSig (indSigs g))) (indSigBI (indSigs g)) =
      indBCI P S g := by
  obtain ⟨hM1, hD, -, -, hS1, hS2⟩ := candFacts P E S g _ _ _ _ _ rfl rfl rfl rfl rfl
  unfold indFastCI indBCI
  have e := allMay_eq (P := P)
    (may := fun h => mayWithB S (indFreeB g) (fun n => (declSet g).contains n) h.name &&
      indSigWithB (fun n => (declSet g).contains n) (indSigs g) h)
    (fun n => (declSet g).contains n) hM1 hD hS1 hS2 (indSigBI (indSigs g))
  rw [← e]
  simp only [declSet_contains]
  rfl

theorem linkChksWithTSXRI_of (I : LinkInput) (P : Clif.Program) (T : List (Clif.Function × Art))
    (g : Clif.Function) (r : Except String Art) :
    linkChksWithTSXRI (LinkCtx.of I P T) (LinkIdx.of P (LinkCtx.of I P T).ents)
      (sigIdx P (LinkCtx.of I P T).S) g r = linkChksTSRI I P T g r := by
  have hF : (LinkCtx.of I P T).F = P.func? := by
    simp only [LinkCtx.of, funcMap_fun]
  have hS : (LinkCtx.of I P T).S = fun n => I.syms.lookup n := by
    simp only [LinkCtx.of, assocMap_fun]
  have hi := indFastCI_eq P (LinkCtx.of I P T).ents (LinkCtx.of I P T).S g
  simp only [linkChksWithTSXRI, linkChksTSRI, linkChksWithTSXR_of, linkChksTSR, hF,
    List.set_cons_zero, List.set_cons_succ, List.cons_append, List.nil_append]
  rw [hi, hS]
  rfl

end E2E.LinkCheck
