import FV.E2E.ProbeOffMachine
import FV.E2E.DeadCleanupPipeline

/-!
# Probe-off compiler provider for a framed stack-address return (#1027)

Replay the checked legacy allocation, clear only `AFunc.probes`, and certify an emitted
single-block leaf that returns the address of its first stack slot. This handles arbitrary
aligned frame sizes, including the large-frame stock test, without authorizing other bodies.
-/

namespace Backend.ProbeOff
open Backend.Proof Backend.Proof.Driver E2E

/-- No function name, slot number, value ID or frame size is particular to this class. -/
def addrSource? (f : Clif.Function) : Option (Clif.SlotId × Clif.ValueId) := do
  let [b] := f.blocks | none
  let [{results := [d], inst := .stackAddr .i64 slot 0}] := b.body | none
  let .ret [r] := b.term | none
  if d = r ∧ (slotLayout f.slots).1.lookup slot = some 0 ∧
      Clif.AbiParam.tys f.sig.returns = [.i64] then some (slot, d) else none

/-- The emitted binary and the layout data used by the proof. -/
structure AddrArtifact where
  af : AFunc
  asm : FnAsm
  bin : FnBin
  slot : Clif.SlotId
  result : Clif.ValueId
  label : Lbl

private def require (ok : Bool) (why : String) : Except String Unit :=
  if ok then .ok () else .error why

private theorem require_ok {ok : Bool} {why : String} {u : Unit}
    (h : require ok why = .ok u) : ok = true := by cases ok <;> simp_all [require]

private def need (o : Option α) (why : String) : Except String α :=
  match o with | none => .error why | some x => .ok x

/-- Optional producer. On success keep this exact artifact, not the probe-enabled emission. -/
def compileAddr (f : Clif.Function) (k : Nat) (rf : RFunc) : Except String AddrArtifact := do
  let (slot, result) ← need (addrSource? f) "probe-off: not a stack-address return"
  let vc ← lowerFunction f
  require (lowerCheck f vc) "probe-off: lowerCheck"
  let vcp ← prepareChecked (cleanupStage f vc)
  checkAlloc vcp rf
  let af ← lowerRFunc vcp rf
  require (decide (af.frameSize % 16 = 0 ∧ af.slotBase = 0)) "probe-off: slot/frame layout"
  let (fa, fb) ← emit k af
  let some (Line.label l) := fa.lines[0]? | throw "probe-off: missing entry label"
  require (decide (fa.lines.toList = .label l :: leafLines af.frameSize addrBody))
    "probe-off: emitted frame/body check"
  return ⟨{ af with probes := false }, fa, fb, slot, result, l⟩

private theorem emit_layout {k : Nat} {af : AFunc} {fa : FnAsm} {fb : FnBin}
    (h : emit k af = .ok (fa, fb)) : fa.layout = .ok fb := by
  simp only [emit, bind_eq_ok] at h
  obtain ⟨g, _, b, hb, h⟩ := h
  cases Except.ok.inj h
  exact hb

/-- All program-side conditions are certified by the executable producer. -/
theorem compileAddr_spec {f : Clif.Function} {k : Nat} {rf : RFunc} {q : AddrArtifact}
    (h : compileAddr f k rf = .ok q) :
    q.af.probes = false ∧ q.af.frameSize % 16 = 0 ∧ q.af.slotBase = 0 ∧
    addrSource? f = some (q.slot, q.result) ∧ q.asm.layout = .ok q.bin ∧
    q.asm.lines.toList = .label q.label :: leafLines q.af.frameSize addrBody := by
  simp only [compileAddr, bind_eq_ok] at h
  obtain ⟨⟨slot, r⟩, hs, vc, hl, _, hcheck, vcp, hprep, _, hra, af, ha, _, hframe, ⟨fa, fb⟩, hef, h⟩ := h
  cases h0 : fa.lines[0]? with
  | none => simp [h0] at h
  | some ln =>
    cases ln <;> simp only [h0, bind_eq_ok] at h
    case label l =>
      obtain ⟨_, hls, hq⟩ := h
      have ht := Except.ok.inj hq
      subst q
      obtain ⟨hal, hb⟩ := decide_eq_true_eq.mp (require_ok hframe)
      have hsrc : addrSource? f = some (slot, r) := by
        cases h : addrSource? f <;> simp_all [need]
      exact ⟨rfl, hal, hb, hsrc, emit_layout hef, decide_eq_true_eq.mp (require_ok hls)⟩
    all_goals cases h

private theorem addrSource_spec {f : Clif.Function} {slot : Clif.SlotId} {d : Clif.ValueId}
    (h : addrSource? f = some (slot, d)) :
    ∃ b, f.entry? = some b ∧ b.body = [{results := [d], inst := .stackAddr .i64 slot 0}] ∧
      b.term = .ret [d] ∧ (slotLayout f.slots).1.lookup slot = some 0 ∧
      Clif.AbiParam.tys f.sig.returns = [.i64] := by
  unfold addrSource? at h
  split at h
  · rename_i b hb
    split at h
    · rename_i d' slot' hbody
      split at h
      · rename_i r hterm
        split at h
        · rename_i hc
          obtain ⟨rfl, ho, hty⟩ := hc
          obtain ⟨rfl, rfl⟩ := Option.some.inj h
          exact ⟨b, by simp [Clif.Function.entry?, hb], hbody, hterm, ho, hty⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- Bytes occupied by the saved x29/x30 pair; source live memory cannot overlap them. -/
def FrameRecord (s : Arm.ArmState) (a : BitVec 64) : Prop :=
  ∃ j < 16, a = spOf s - 16#64 + BitVec.ofNat 64 j

/-- The probe-disabled artifact refines CLIF for the checked stack-address class. The source
slot placement and live-memory separation are the ordinary ABI memory premises. -/
theorem backend_correct_probe_off_addr {f : Clif.Function} {k : Nat} {rf : RFunc} {q : AddrArtifact}
    (hc : compileAddr f k rf = .ok q) {X : ExtSem} {H : ArmHooks}
    {env : Clif.Env} {p : Clif.Program} {base ra : BitVec 64} {s : Arm.ArmState}
    (hent : AbiEntry q.bin base ra s) (hroom : q.af.frameSize + 16 ≤ (spOf s).toNat)
    {cs : Clif.State} {args : List Clif.Val} {syms : String → Option Nat}
    (hentry : ClifEntry f args cs)
    (hslots : SlotRel f (spOf s - 16#64 - BitVec.ofNat 64 q.af.frameSize).toNat cs.frame.slots)
    (hmem : MemRel (FrameRecord s) syms cs.mem s) (fuel : Nat) :
    ArmRefines q.bin base ra (ArmStepX X H q.asm) s (Clif.runLoop env p fuel cs) := by
  obtain ⟨_, hal, _, hsrc, hl, hls⟩ := compileAddr_spec hc
  obtain ⟨b, hb, hbody, hterm, hslot, hty⟩ := addrSource_spec hsrc
  obtain ⟨b', hb', hsbody, hsterm, _, _⟩ := hentry.entry
  rw [hb] at hb'; cases hb'
  rw [hbody] at hsbody
  rw [hterm] at hsterm
  cases fuel with
  | zero => trivial
  | succ n =>
    cases hLookup : cs.frame.slots.lookup q.slot with
    | none => simp [Clif.runLoop_succ, Clif.step, hsbody, Clif.evalInst, hLookup,
        Clif.Res.ofOption, bind, Clif.Res.bind, ArmRefines]
    | some addr =>
      let v := Clif.Val.ofInt .i64 addr
      let cs' : Clif.State := {cs with frame := {cs.frame with regs := cs.frame.regs.set q.result v, body := []}}
      have h1 : Clif.step env p cs = .next cs' := by
        simp [Clif.step, hsbody, Clif.evalInst, hLookup, Clif.Res.ofOption,
          bind, Clif.Res.bind, pure, Clif.continueWith, Clif.Regs.setMany, v, cs']
      rw [Clif.runLoop_succ, h1]
      cases n with
      | zero => trivial
      | succ n =>
        change ArmRefines _ _ _ _ _ (Clif.runLoop env p (n + 1) cs')
        have h2 : Clif.step env p cs' =
            .done [v] ((cs.mem.free (cs.frame.slots.map (·.2))).leave) := by
          simp [Clif.step, Clif.stepTerm, cs', hsterm, Clif.Frame.getMany, Clif.Frame.get,
            Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, Clif.Val.ofInt,
            Clif.checkTys, v, hentry.func, hentry.callers, hty, Clif.Res.check]
        rw [Clif.runLoop_succ, h2]
        obtain ⟨off, hOff, haddr⟩ := hslots q.slot addr hLookup
        rw [hslot] at hOff; cases hOff
        obtain ⟨ticks, hret, hx, hm⟩ := addr_run (X := X) (H := H) hl hls hent hroom hal
        refine ⟨ticks, hret, ?_, ?_⟩
        · intro j v' hj
          cases j with
          | zero =>
            have e : v = v' := Option.some.inj hj
            subst v'
            rw [hx]
            let a := spOf s - 16#64 - BitVec.ofNat 64 q.af.frameSize
            change lo64 (ofX a) = BitVec.ofInt 64 ((addr : Int) + 0)
            rw [Int.add_zero, haddr, Nat.add_zero, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
            simp [a, lo64, ofX, BitVec.setWidth_setWidth_of_le]
          | succ j => simp at hj
        · apply memAgree_of (memRel_leave (memRel_free hmem _))
          intro a ha
          exact hm a fun j hj he => ha ⟨j, hj, he⟩

end Backend.ProbeOff
