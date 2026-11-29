import FV.E2E.VerifiableT
import FVTest.E2E.FloatFinalT
import FVTest.Backend.FloatArithCtxT
import FV.E2E.FinalTCF
import FV.Front.Raw

/-!
Witnesses of #419 slice A: a `try_call_indirect` whose signature takes or returns `f32`/`f64`.

* `fTI`: a `try_call_indirect` of signature `(i64, f64, i64, i64) -> i64, i64` (the shape of
  criterion's `dyn ValueFormatter::scale_values` calls) in a function with an `f64` extern.
  `lowerFunction` gives it the typed data (`tryCallDataL` = `tryCallDataCI`), the validator
  `lowerCheckTCF` accepts its lowering, and the integer data `tryCallDataC` rejects the terminator
  (`badTryIndB`).
* `loweringTCF_of_check_tryInd_old_false`: the statement of `Driver.loweringTCF_of_check` before
  #419 slice A (the shape `LowerShapeTCS InstScope.tflo`, whose `try_call` facts take
  `tryCallDataC`) is false: `lowerCheckTCF` accepts `fTI`'s lowering.
* `termIntPos_of_functionETCF_old_false`: the statement of `Driver.termIntPos_of_functionETCF`
  before #419 slice A (no premise on `try_call_indirect` signatures) is false: `fTI` is in
  `Compile.functionETCF` and its `try_call_indirect` passes an `f64` argument.
* `premises_ti`, `premises_crit`: `backend_correct_finalTCF`'s decided premises (the subset, the
  compiled code, the covered forms) for `fTI` and for a real survey function, criterion's
  `iteration_times_figure` (`floattryind/criterion_iteration_times_figure.opt.clif`: itertools
  debug, a `dyn ValueFormatter` call through `try_call_indirect`, left out before #419 slice A;
  the dump with the comment lines that `Front.readDump` does not read removed, decoded as
  `lean-backend` decodes a dump);
  `backend_correct_finalTCF_crit` applies the final theorem to it.

Checks by `native_decide` (witness only). `lake build FVTest.E2E.FloatTryIndWitness`.
-/

open Backend Backend.Proof Backend.Proof.Driver E2E

namespace FloatTryIndWitness

open FloatFinalT

/-- A `try_call_indirect` with an `f64` argument (`dyn ValueFormatter`'s shape), in a function
with an `f64` extern. -/
def fTI : Clif.Function := fnOfTextA
  "function %ti(i64, i64, f64) -> i64 system_v {\n    sig0 = (i64, f64, i64, i64) -> i64, i64 system_v\n    fn0 = %g(f64) -> f64\n\nblock0(v0: i64, v1: i64, v2: f64):\n    try_call_indirect v0(v1, v2, v1, v1), sig0, block1(ret0, ret1), [ tag0: block2(exn0) ]\n\nblock1(v3: i64, v4: i64):\n    return v3\n\nblock2(v5: i64):\n    return v5\n}\n"

/-- Decode the function of a dump text (`Front.readDump`, `Front.unitTable`, `Front.decodeFn`);
the default function if it fails. -/
def decodeDump (s : String) : Clif.Function :=
  match (do
      let d ← Front.readDump s
      let ρ ← Front.unitTable [d]
      Front.decodeFn ρ d : Except String Clif.Function) with
  | .ok f => f
  | .error _ => default

/-- criterion's `plot::gnuplot_backend::iteration_times::iteration_times_figure` (itertools,
debug; `_RNxC9criterion12HlUu8Ybc0PcA`). -/
def fCrit : Clif.Function :=
  decodeDump (include_str "floattryind/criterion_iteration_times_figure.opt.clif")

/-- A block of `f` ends in a `try_call_indirect` that the integer data `tryCallDataC` rejects. -/
def badTryIndB (f : Clif.Function) : Bool :=
  f.blocks.any fun B => match B.term with
    | .tryCallIndirect .. => !(tryCallDataC f B.term).toBool
    | _ => false

/-- A block of `f` ends in a `try_call_indirect` with a float-class argument in `buildCtx`'s
context (`floatTryArgs`). -/
def floatTryArgsB (f : Clif.Function) : Bool :=
  match buildCtx f with
  | .ok (ctx, _, _) => f.blocks.any fun B => floatTryArgs ctx B.term
  | .error _ => false

#guard Compile.functionETCF fTI && !Compile.functionETC fTI && badTryIndB fTI && floatTryArgsB fTI
#guard fCrit.name == "_RNxC9criterion12HlUu8Ybc0PcA" && Compile.functionETCF fCrit &&
  !Compile.functionETC fCrit && badTryIndB fCrit && floatTryArgsB fCrit
#guard (unverifiedReason? fTI).isNone && (unverifiedReason? fCrit).isNone

/-- The validator accepts `fTI`'s lowering. -/
theorem lowerCheckTCF_ti : lowerCheckTCF fTI (FloatDriverT.vcOf fTI) = true := by
  native_decide

/-- **The statement of `Driver.loweringTCF_of_check` before #419 slice A is false**: the shape
`LowerShapeTCS InstScope.tflo` gives every `try_call_indirect` the integer data `tryCallDataC`,
which rejects `fTI`'s (`badTryIndB`), whose lowering the validator accepts. -/
theorem loweringTCF_of_check_tryInd_old_false :
    ¬ ∀ (f : Clif.Function) (vc : VCode), lowerCheckTCF f vc = true →
      ∃ ctx st0 R gn bl A, LowerShapeTCS InstScope.tflo f vc ctx st0 R gn bl ∧
        Cert f ctx st0 gn bl A ∧ ∀ B ∈ f.blocks, BrIdxTyped ctx B.term := by
  intro h
  obtain ⟨ctx, st0, R, gn, bl, A, hs, -, -⟩ := h fTI _ lowerCheckTCF_ti
  have hbad : badTryIndB fTI = true := by native_decide
  obtain ⟨B, hB, hb⟩ := List.any_eq_true.mp hbad
  obtain ⟨bi, hbi⟩ := List.mem_iff_getElem?.mp hB
  have hlt : bi < bl.length := by rw [hs.len]; exact (List.getElem?_eq_some_iff.mp hbi).1
  obtain ⟨vb, -, -, -, -, -, -, htry, -⟩ := hs.blk bi B bl[bi] hbi (List.getElem?_eq_getElem hlt)
  cases hterm : B.term with
  | tryCallIndirect c args et =>
    obtain ⟨T, -, hd, -⟩ := htry et (.inr ⟨c, args, hterm⟩)
    rw [hterm] at hb hd
    simp [hd, Except.toBool] at hb
  | _ => rw [hterm] at hb; simp at hb

/-- **The statement of `Driver.termIntPos_of_functionETCF` before #419 slice A is false**: `fTI`
is in `Compile.functionETCF`, and its `try_call_indirect` (no direct `try_call`) passes an `f64`
argument, which is in no integer position. -/
theorem termIntPos_of_functionETCF_old_false :
    ¬ ∀ (f : Clif.Function), Compile.functionETCF f = true →
      ∀ (ctx : Ctx) (ranges : Array (Nat × Nat)) (st0 : LState),
        buildCtx f = .ok (ctx, ranges, st0) → ∀ B ∈ f.blocks,
          (∀ fn args et, B.term ≠ .tryCall fn args et) → TermIntPos ctx B.term := by
  intro h
  have hT : Compile.functionETCF fTI = true := by native_decide
  have hfa : floatTryArgsB fTI = true := by native_decide
  unfold floatTryArgsB at hfa
  split at hfa
  · rename_i ctx ranges st0 hb
    obtain ⟨B, hB, hft⟩ := List.any_eq_true.mp hfa
    have hTI := h fTI hT ctx ranges st0 hb B hB
    cases hterm : B.term with
    | tryCallIndirect c args et =>
      rw [hterm] at hft hTI
      simp only [floatTryArgs, List.any_eq_true, beq_iff_eq] at hft
      obtain ⟨x, hx, hcls⟩ := hft
      cases hty : ctx.valueType? x with
      | none => rw [hty] at hcls; simp at hcls
      | some t =>
        rw [hty] at hcls
        have hip := hTI (fun fn args' et' h' => by cases h') x
          (by simp [Compile.termIntOperands, hx]) t hty
        simp [valClass_of_eCTys hip] at hcls
    | _ => rw [hterm] at hft; simp [floatTryArgs] at hft
  · cases hfa

/-- `CompiledTCF` of a function at `k = 0`, each stage decided. -/
local macro "compiled_tcf" f:term : tactic => `(tactic| (
  refine ⟨?_, by native_decide, ?_, by native_decide, ?_, ?_, ?_, ?_⟩
  · have hok : (lowerFunction $f).toBool = true := by native_decide
    unfold FloatDriverT.vcOf
    cases h : lowerFunction $f with
    | error e => rw [h] at hok; cases hok
    | ok vc => rfl
  · have hok : (Backend.prepare (FloatDriverT.vcOf $f)).toBool = true := by native_decide
    unfold vcpOf
    cases h : Backend.prepare (FloatDriverT.vcOf $f) with
    | error e => rw [h] at hok; cases hok
    | ok vcp => rfl
  · have hok : (checkAlloc (vcpOf $f) (rfOf $f)).isOk = true := by native_decide
    cases h : checkAlloc (vcpOf $f) (rfOf $f) with
    | error e => rw [h] at hok; cases hok
    | ok u => rfl
  · have hok : (lowerRFunc (vcpOf $f) (rfOf $f)).toBool = true := by native_decide
    unfold afOf
    cases h : lowerRFunc (vcpOf $f) (rfOf $f) with
    | error e => rw [h] at hok; cases hok
    | ok af => rfl
  · have hok : (emitFunc 0 (afOf $f)).toBool = true := by native_decide
    unfold faOf
    cases h : emitFunc 0 (afOf $f) with
    | error e => rw [h] at hok; cases hok
    | ok fa => rfl
  · have hok : (faOf $f).layout.toBool = true := by native_decide
    unfold fbOf
    cases h : (faOf $f).layout with
    | error e => rw [h] at hok; cases hok
    | ok fb => rfl))

/-- `backend_correct_finalTCF`'s decided premises for `f`: the subset, the compiled code, the
covered forms. -/
def Premises (f : Clif.Function) : Prop :=
  InSubsetTCF { funcs := [] } f ∧
    CompiledTCF f 0 (FloatDriverT.vcOf f) (vcpOf f) (rfOf f) (afOf f) (faOf f) (fbOf f) ∧
    FormsCovered ⟨(faOf f).k, (afOf f).slotBase⟩ (vcpOf f)

/-- **Witness**: `fTI` meets them. -/
theorem premises_ti : Premises fTI :=
  ⟨InSubsetTCF.of_verifiableTCF (by native_decide) fun _ => rfl, by compiled_tcf fTI,
    (formsCoveredB_iff _ _).mp (by native_decide)⟩

/-- **Witness**: criterion's `iteration_times_figure` (a survey function left out before #419
slice A) meets them. -/
theorem premises_crit : Premises fCrit :=
  ⟨InSubsetTCF.of_verifiableTCF (by native_decide) fun _ => rfl, by compiled_tcf fCrit,
    (formsCoveredB_iff _ _).mp (by native_decide)⟩

/-- **The typed final theorem applies to criterion's `iteration_times_figure`** (its
`dyn ValueFormatter` call a `try_call_indirect` with an `f64` argument): with its subset, compiled
code and form coverage discharged above, the Arm run of the compiled function refines the CLIF
run, under the remaining run/link contracts. -/
theorem backend_correct_finalTCF_crit
    {X : ExtSem} {H : ArmHooks} {syms : String → Option Nat} {slotOff : Nat} {env : Clif.Env}
    {K : Nat}
    (hC : ∀ s, CalleeOk (frameW K (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase
      (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).size (afOf fCrit) s) K X H
      (vcpOf fCrit).CallSite)
    (hCT : (∃ B ∈ fCrit.blocks, B.term.isTry = true) → ∀ s, CalleeTryOk
      (frameW K (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase
        (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).size (afOf fCrit) s) X H
        (vcpOf fCrit).TrySite)
    (hTls : hasTls fCrit = true → ∀ s, TlsOk
      (frameW K (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase
        (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).size (afOf fCrit) s) K X H)
    (hX : ∀ s, XCallsOk env (fCrit.externs.map (·.2)) (fun sl cm w =>
      Rel.holds ⟨frameW K (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase
        (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).size (afOf fCrit) s, syms,
        slotOff, (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase⟩ fCrit sl cm w) X)
    (hXI : ∀ s, XCallsIndOk env (indSigs fCrit) (fun sl cm w =>
      Rel.holds ⟨frameW K (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase
        (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).size (afOf fCrit) s, syms,
        slotOff, (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase⟩ fCrit sl cm w) X)
    (hsym : ∀ n b, syms n = some b → X.sym n 0 = BitVec.ofNat 64 b)
    (hslot : (afOf fCrit).slotBase = slotOff)
    {base ra : BitVec 64} {s w₀ : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State}
    (hent : AbiEntry (fbOf fCrit) base ra s) (hres : StackAvail K (afOf fCrit) s)
    (hbe : BodyEntry (afOf fCrit) s w₀)
    (hargs : ArgsIn fCrit.sig args s) (hcs : ClifEntry fCrit args cs)
    (hrel : Rel.holds ⟨frameW K (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase
      (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).size (afOf fCrit) s,
      syms, slotOff, (RAFrame.compute (vcpOf fCrit) (rfOf fCrit)).intBase⟩ fCrit
        cs.frame.slots cs.mem w₀)
    (htr : TrapsExplicit env { funcs := [] } cs) (fuel : Nat) :
    ArmRefinesT (fbOf fCrit) base ra (ArmStepX X H (faOf fCrit)) s
      (Clif.runLoop env { funcs := [] } fuel cs) :=
  backend_correct_finalTCF premises_crit.1 premises_crit.2.1 premises_crit.2.2 hC hCT hTls hX hXI
    hsym hslot hent hres hbe hargs hcs hrel htr fuel

end FloatTryIndWitness
