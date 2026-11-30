import FV.E2E.FmaLeaf
import FV.E2E.DeadCleanupRegLevel
import FV.E2E.DeadCleanupContracts

/-!
# Admission of an emitted scalar FMA leaf

The gate checks the original CLIF and the *prepared* VCode used by the allocation,
then rechecks the allocation, reproduces the assembly and lays it out. Checking the prepared
block directly means that neither an ISLE trace nor an equivalence with unprepared code is an
admission premise. In particular this does not relax any deterministic compiler theorem.
-/

namespace E2E.FmaLeaf

open Backend Backend.Proof Backend.Proof.Driver

structure Shape where
  width : Width
  both : Bool
  dest : Nat

/-- The only retained code for this source shape: typed ABI arguments, the correct fused
instruction and the very same result at the float ABI return. -/
def Shape.insts (s : Shape) : Array MInst :=
  #[.args argRegs, retainedInst s.dest s.width s.both .float .float .float, .rets (retRegs s.dest)]

private def candidate (f : Clif.Function) (vc : VCode) : Option Shape := do
  let vb ← vc.blocks[0]?
  let MInst.fpuRRRR op _ (Reg.vreg d .float) _ _ _ ← vb.insts[1]? | none
  let both ← match op with | .mSub => some false | .nMAdd => some true | _ => none
  let w ← match f.sig.returns with
    | [{ ty := .f32, .. }] => some Width.f32
    | [{ ty := .f64, .. }] => some Width.f64
    | _ => none
  pure ⟨w, both, d⟩

private def shapeOk (f : Clif.Function) (vc : VCode) (s : Shape) : Bool :=
  decide (f.blocks = [block s.width s.both] ∧ f.slots = [] ∧
    f.sig.params = List.replicate 3 { ty := s.width.ty } ∧
    f.sig.returns = [{ ty := s.width.ty }] ∧ vc.blocks.size = 1) &&
    vc.blocks[0]?.any (fun vb => decide (vb.insts = s.insts))

/-- Recognize the leaf semantically relevant shapes, independently of names and of the
origin of the emitted code. -/
def check (f : Clif.Function) (vc : VCode) : Option Shape :=
  (candidate f vc).filter (shapeOk f vc)

structure ShapeOk (f : Clif.Function) (vc : VCode) (s : Shape) : Prop where
  blocks : f.blocks = [block s.width s.both]
  slots : f.slots = []
  params : Clif.AbiParam.tys f.sig.params = [s.width.ty, s.width.ty, s.width.ty]
  returns : Clif.AbiParam.tys f.sig.returns = [s.width.ty]
  locs : locsOf f.sig = [.reg (.v 0), .reg (.v 1), .reg (.v 2)]
  code : ∃ vb, vc.blocks = #[vb] ∧ vb.insts = s.insts

theorem check_sound {f : Clif.Function} {vc : VCode} {s : Shape} (h : check f vc = some s) :
    ShapeOk f vc s := by
  have hs := (Option.filter_eq_some_iff.mp h).2
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hs
  obtain ⟨⟨hb, hs, hp, hr, hn⟩, vb, hvb, hi⟩ := hs
  have hl : locsOf f.sig = [.reg (.v 0), .reg (.v 1), .reg (.v 2)] := by
    unfold locsOf sigArgLocs sigArgs
    rw [hp]
    cases s.width <;> rfl
  have he : vc.blocks = #[vb] := by
    apply Array.ext
    · exact hn
    · intro i h₁ h₂
      have e : i = 0 := by omega
      subst i
      exact (Array.getElem?_eq_some_iff.mp hvb).2
  refine ⟨hb, hs, ?_, ?_, hl, vb, he, hi⟩
  · rw [hp]; rfl
  · rw [hr]; rfl

/-- Result of checking the recorded prepared code, allocation, and emitted assembly. -/
structure Artifact where
  shape : Shape
  af : AFunc
  fb : FnBin

private def asmEq (a b : FnAsm) : Bool := decide (a.name = b.name ∧ a.k = b.k ∧
  a.lines = b.lines ∧ a.size = b.size ∧ a.traps = b.traps ∧ a.alias = b.alias)

private theorem asmEq_sound {a b : FnAsm} (h : asmEq a b = true) : a = b := by
  cases a; cases b
  simpa [asmEq, FnAsm.mk.injEq] using h

private def artifactFlags (af : AFunc) (fa : FnAsm) (vc : VCode) : Bool :=
  !af.frame && fa.leafChk && formsCoveredB ⟨fa.k, af.slotBase⟩ vc

/-- Check that `fa` is exactly the emitted frameless artifact for `vc` and `rf`. The check
uses the same frame-preservation input as the driver, and neither changes the artifact nor
requires that another compilation route reproduce it. -/
def checkArtifact (f : Clif.Function) (vc : VCode) (rf : RFunc) (preserveFramePointers : Bool)
    (fa : FnAsm) : Option Artifact := do
  let s ← check f vc
  let .ok () := checkAlloc vc rf | none
  let raw ← (lowerRFunc vc rf).toOption
  let af := frameless preserveFramePointers vc raw
  if artifactFlags af fa vc then
    let generated ← (emitFunc fa.k af).toOption
    if asmEq generated fa then
      let fb ← fa.layout.toOption
      pure ⟨s, af, fb⟩
    else none
  else none

structure ArtifactOk (f : Clif.Function) (vc : VCode) (rf : RFunc) (fa : FnAsm)
    (a : Artifact) : Prop where
  shape : ShapeOk f vc a.shape
  allocation : AllocAF vc rf a.af
  checked : AllocChecked vc rf
  frameless : a.af.frame = false
  leaf : fa.leafChk = true
  forms : FormsCovered ⟨fa.k, a.af.slotBase⟩ vc
  emitted : emitFunc fa.k a.af = .ok fa
  laidOut : fa.layout = .ok a.fb

theorem checkArtifact_sound {f : Clif.Function} {vc : VCode} {rf : RFunc} {pfp : Bool}
    {fa : FnAsm} {a : Artifact} (h : checkArtifact f vc rf pfp fa = some a) :
    ArtifactOk f vc rf fa a := by
  unfold checkArtifact at h
  cases hs : check f vc with
  | none => simp [hs] at h
  | some s =>
    rw [hs] at h
    simp only [bind, Option.bind_some] at h
    cases hreg : checkAlloc vc rf with
    | error e => simp [hreg] at h
    | ok u =>
      cases u
      rw [hreg] at h
      cases ha : lowerRFunc vc rf with
      | error e => simp [ha, Except.toOption] at h
      | ok raw =>
        simp only [ha, Except.toOption, Option.bind_some] at h
        let af := frameless pfp vc raw
        change (if artifactFlags af fa vc then _ else none) = some a at h
        by_cases hf : artifactFlags af fa vc = true
        · simp only [hf, ite_true] at h
          change ((emitFunc fa.k af).toOption.bind _) = some a at h
          cases he : emitFunc fa.k af with
          | error e => simp [he, Except.toOption] at h
          | ok fa' =>
            simp only [he, Except.toOption, Option.bind_some] at h
            by_cases hagree : asmEq fa' fa = true
            · simp only [hagree, ite_true] at h
              cases hl : fa.layout with
              | error e => simp [hl] at h
              | ok fb =>
                simp only [hl, Option.bind_some] at h
                change some (⟨s, af, fb⟩ : Artifact) = some a at h
                have := Option.some.inj h
                subst a
                simp only [artifactFlags, Bool.and_eq_true, Bool.not_eq_true'] at hf
                exact ⟨check_sound hs, AllocAF.of_frameless pfp ha, allocChecked_of_checkAlloc hreg,
                  hf.1.1, hf.1.2, (formsCoveredB_iff _ _).mp hf.2,
                  (asmEq_sound hagree) ▸ he, hl⟩
            · simp [hagree] at h
        · simp [hf] at h

private theorem typed_args {w : Width} {vs : List Clif.Val}
    (h : vs.map (·.ty) = [w.ty, w.ty, w.ty]) : ∃ x y z, vs = args w x y z := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at h
  rcases a with ⟨ta, x⟩
  rcases b with ⟨tb, y⟩
  rcases c with ⟨tc, z⟩
  rcases h with ⟨rfl, rfl, rfl⟩
  exact ⟨x, y, z, rfl⟩

private theorem noCallSite {vc : VCode} {s : Shape} {vb : VBlock}
    (hb : vc.blocks = #[vb]) (hi : vb.insts = s.insts) (info : CallInfo) :
    ¬ vc.CallSite info := by
  rintro ⟨b, vb', k, h, hc⟩
  rw [hb] at h
  obtain ⟨bound, eq⟩ := Array.getElem?_eq_some_iff.mp h
  have e : b = 0 := by simpa using bound
  subst b
  change vb = vb' at eq
  subst vb'
  rw [hi] at hc
  have bound : k < 3 := by
    rcases hc with h | ⟨_, h⟩ <;> exact (Array.getElem?_eq_some_iff.mp h).1
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;>
    rcases hc with h | ⟨_, h⟩ <;> cases h

/-- An external semantic environment suitable for a leaf with no calls or exceptional hooks. -/
def ext : ExtSem := ⟨fun _ _ _ => none, fun _ _ => 0, 0, fun _ _ => Arm.PState.zero⟩

/-- The standard return-address hook, never invoked by the admitted leaf. -/
def hooks : ArmHooks := ⟨fun _ s => Arm.w .PC (Arm.r .PC s + 4) s, fun _ _ s => s⟩

/-- A successful artifact admission suffices for a return with the same concrete bits as
one permitted CLIF execution. The remaining hypotheses are run/ABI and world contracts;
there is no checkable compiler premise in addition to `checkArtifact`. -/
theorem backend_correct_fma_leaf {f : Clif.Function} {vc : VCode} {rf : RFunc}
    {pfp : Bool} {fa : FnAsm} {a : Artifact} (admitted : checkArtifact f vc rf pfp fa = some a)
    {K : Nat} {env : Clif.Env} {cp : Clif.Program}
    {syms : String → Option Nat}
    {base ra : BitVec 64} {s world : Arm.ArmState} {source : Clif.State} {vs : List Clif.Val}
    (entry : AbiEntry a.fb base ra s) (stack : StackAvail K a.af s)
    (body : BodyEntry a.af s world) (arguments : ArgsIn f.sig vs s)
    (entered : ClifEntry f vs source)
    (memory : MemRel (frameW K (RAFrame.compute vc rf).intBase
      (RAFrame.compute vc rf).size a.af s) syms source.mem world) (fuel : Nat) :
    ∃ r n, Clif.RunLoopFma env cp (fuel + (block a.shape.width a.shape.both).body.length + 1) source
        (.returned [⟨a.shape.width.ty, r⟩] source.mem.leave) ∧
      ArmRet ra s (runX (ArmStepX ext hooks fa) n s) ∧
      VHolds ⟨a.shape.width.ty, r⟩ (regVal (runX (ArmStepX ext hooks fa) n s) (.v 0)) ∧
      MemAgree source.mem.leave (runX (ArmStepX ext hooks fa) n s) := by
  have ac := checkArtifact_sound admitted
  let F := frameW K (RAFrame.compute vc rf).intBase (RAFrame.compute vc rf).size a.af
  let ctx : FnCtx := ⟨fa.k, a.af.slotBase⟩
  obtain ⟨vb, vblocks, vcode⟩ := ac.shape.code
  have ht : vc.hasTryCall = false := by
    unfold VCode.hasTryCall
    simp only [vblocks, ← Array.any_toList, List.any_cons, List.any_nil,
      vcode, Shape.insts, retainedInst, Bool.or_false]
  have hl : vc.hasTls = false := by
    unfold VCode.hasTls
    simp only [vblocks, ← Array.any_toList, List.any_cons, List.any_nil,
      vcode, Shape.insts, retainedInst, Bool.or_false]
  have callee : ∀ u, CalleeOk (F u) K ext hooks vc.CallSite :=
    fun _ => ⟨fun _ info h => (noCallSite vblocks vcode info h).elim,
      fun _ _ _ _ => Arm.r_of_w_same .., fun _ _ _ _ _ h => by cases h⟩
  have reg := regLevelCorrect_backend_ex_value ac.checked ac.allocation (fun _ => ac.leaf)
    ac.emitted ac.laidOut ac.forms callee (fun h => by rw [ht] at h; cases h)
    (fun h => by rw [hl] at h; cases h)
  obtain ⟨x, y, z, rfl⟩ := typed_args (entered.sig.trans ac.shape.params)
  have atEntry : ArgsAtEntry (F s) f.sig (args a.shape.width x y z) world := by
    intro loc v hv
    have hm := (List.of_mem_zip hv).1
    have ha := arguments loc v hv
    rw [ac.shape.locs] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have preserved (n : Nat) (hn : n < 8) : regVal world (.v n) = regVal s (.v n) :=
      body.argsV n hn
    rcases hm with rfl | rfl | rfl
    · simpa only [← preserved 0 (by decide)] using ha
    · simpa only [← preserved 1 (by decide)] using ha
    · simpa only [← preserved 2 (by decide)] using ha
  exact arm_returns (vc := vc) (env := env) (cp := cp) (s := source) (syms := syms)
    entry stack body (fun _ _ => ⟨fun _ _ _ h => h, fun _ h => h⟩) reg
    (d := a.shape.dest) (w := a.shape.width) (both := a.shape.both) (fuel := fuel)
    (fun ρ => returns_of_block (ρ := ρ) (by rw [vblocks]; rfl) vcode ac.shape.blocks
      ac.shape.slots ac.shape.returns ac.shape.locs (DeadCleanup.refines_valueSem (F s) ctx ext)
      (DeadCleanup.driverSem_valueSem (F s) ctx ext) entered atEntry memory fuel)

end E2E.FmaLeaf
