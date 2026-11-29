import FV.E2E.ProbeOffMemSource

/-!
# Checked probe-off scalar stack-memory artifacts (#1027)

The existing compiler produces the artifact; source shape, no-probe frame and actual emitted
instructions are checked before accepting it. The source and ARM sides share the same
computed stack-slot offset. Neither an allocator proof nor a stock artifact is trusted.
-/

namespace Backend.ProbeOff
open Backend.Proof Backend.Proof.Driver E2E

structure MemArtifact where
  af : AFunc
  asm : FnAsm
  bin : FnBin
  source : SlotSource
  slotOff : Nat
  label : Lbl

def MemArtifact.offset (q : MemArtifact) : Nat := q.slotOff + q.source.disp

private def need (o : Option α) (msg : String) : Except String α :=
  match o with | some x => .ok x | none => .error msg
private def require (ok : Bool) (msg : String) : Except String Unit :=
  if ok then .ok () else .error msg

private theorem need_ok {o : Option α} {msg : String} {a : α}
    (h : need o msg = .ok a) : o = some a := by cases o <;> simp_all [need]
private theorem require_ok {ok : Bool} {msg : String} {u : Unit}
    (h : require ok msg = .ok u) : ok = true := by cases ok <;> simp_all [require]

/-- Optional producer for a checked scalar i64 stack-load, store or store/reload leaf. -/
def compileMem (f : Clif.Function) (k : Nat) (rf : RFunc) : Except String MemArtifact := do
  let g ← need (memSource? f) "probe-off: unsupported scalar stack-memory leaf"
  let off ← need ((slotLayout f.slots).1.lookup g.slot) "probe-off: unknown slot"
  let vc ← lowerFunction f
  require (lowerCheck f vc) "probe-off: lowerCheck"
  let vp ← prepareChecked (cleanupStage f vc)
  checkAlloc vp rf
  let af ← lowerRFunc vp rf
  let d := off + g.disp
  require (decide (af.slotBase = 0 ∧ af.frameSize % 16 = 0 ∧ d + 8 ≤ af.frameSize) && slotOffsetOK d)
    "probe-off: slot/frame layout"
  let (fa, fb) ← emit k af
  let some (Line.label l) := fa.lines[0]? | throw "probe-off: missing entry label"
  require (decide (fa.lines.toList = .label l :: leafLines af.frameSize (g.kind.lines d)))
    "probe-off: emitted frame/body check"
  return ⟨{ af with probes := false }, fa, fb, g, off, l⟩

theorem compileMem_spec {f : Clif.Function} {k : Nat} {rf : RFunc} {q : MemArtifact}
    (h : compileMem f k rf = .ok q) :
    q.af.probes = false ∧ q.af.slotBase = 0 ∧ q.af.frameSize % 16 = 0 ∧
    q.offset + 8 ≤ q.af.frameSize ∧ slotOffsetOK q.offset = true ∧
    memSource? f = some q.source ∧ (slotLayout f.slots).1.lookup q.source.slot = some q.slotOff ∧
    q.asm.layout = .ok q.bin ∧
    q.asm.lines.toList = .label q.label :: leafLines q.af.frameSize (q.source.kind.lines q.offset) := by
  simp only [compileMem, bind_eq_ok] at h
  obtain ⟨g, hg, off, ho, vc, hl, _, hcheck, vp, hprep, _, hra, af, ha, _, hframe, ⟨fa, fb⟩, hef, h⟩ := h
  cases h0 : fa.lines[0]? with
  | none => simp [h0] at h
  | some ln =>
    cases ln <;> simp only [h0, bind_eq_ok] at h
    case label l =>
      obtain ⟨_, hls, hq⟩ := h
      have ht := Except.ok.inj hq
      subst q
      have hf := require_ok hframe
      simp only [Bool.and_eq_true] at hf
      obtain ⟨hf, hok⟩ := hf
      obtain ⟨hsb, hal, hfit⟩ := decide_eq_true_eq.mp hf
      simp only [emit, bind_eq_ok] at hef
      obtain ⟨asm, _, words, hw, he⟩ := hef
      have hpair := Except.ok.inj he
      cases hpair
      exact ⟨rfl, hsb, hal, hfit, hok, need_ok hg, need_ok ho, hw, decide_eq_true_eq.mp (require_ok hls)⟩
    all_goals cases h

private theorem memAtPrologue {F : BitVec 64 → Prop} {syms} {m : Clif.Mem}
    {s u : Arm.ArmState} (hm : MemRel F syms m s) (h : ∀ a, ¬ F a → u.mem a = s.mem a) :
    MemRel F syms m u := by
  refine ⟨fun a b ha hb => ?_, hm.valid, hm.symbols⟩
  have hh := (hm.valid a 1 ha).2 0 (by decide)
  simp only [Nat.add_zero] at hh
  rw [← hm.bytes a b ha hb]
  exact h _ hh

private theorem agreeAtReturn {F : BitVec 64 → Prop} {syms} {m : Clif.Mem}
    {u w : Arm.ArmState} (hm : MemRel F syms m u) (bases : List Nat) (h : w.mem = u.mem) :
    MemAgree (m.free bases).leave w :=
  memAgree_of (memRel_leave (memRel_free hm bases)) (fun a _ => congrFun h a)

private theorem loadWord {F : BitVec 64 → Prop} {syms} {m : Clif.Mem} {u : Arm.ArmState}
    (hm : MemRel F syms m u) {A : Nat} {fl : Clif.MemFlags} (hle : fl.endianness ≠ some .big)
    {raw : BitVec 64} (h : m.load fl A 8 64 = .ok raw) :
    Arm.read_mem_bytes 8 (BitVec.ofNat 64 A) u = raw := by
  unfold Clif.Mem.load at h
  obtain ⟨_, ha, hb⟩ := res_bind_eq_ok h
  have hv := checkAccess_ok ha
  rw [big_false hle] at hb
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  symm
  refine readBits_getLsbD_eq (res_ofOption_ok hb) (hm.valid A 8 hv).1 ?_ j
  exact fun i hi b h => hm.bytes _ b (valid_sub hv hi) h

private theorem storeWord {F : BitVec 64 → Prop} {syms} {m m' : Clif.Mem} {u : Arm.ArmState}
    (hm : MemRel F syms m u) {A : Nat} {fl : Clif.MemFlags} (hle : fl.endianness ≠ some .big)
    {x : BitVec 64} (hs : m.store fl A 8 x = .ok m') :
    MemRel F syms m' (Arm.write_mem_bytes 8 (BitVec.ofNat 64 A) x u) := by
  unfold Clif.Mem.store at hs
  obtain ⟨_, hv, hs⟩ := res_bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := res_bind_eq_ok hs
  have hAv := checkAccess_ok hv
  rw [big_false hle] at hs
  change Clif.Res.ok (m.writeBits false A 8 x) = .ok m' at hs
  cases hs
  refine ⟨fun a b ha hb => ?_, hm.valid, hm.symbols⟩
  have h64 := (hm.valid a 1 ha).1
  rw [read_mem_write_mem_bytes x u (hm.valid A 8 hAv).1 (by omega)]
  rw [Backend.Proof.writeBits_bytes] at hb
  split at hb <;> rename_i hh
  · rw [ite_eq_left hh]; exact Option.some.inj hb
  · rw [ite_eq_right hh]; exact hm.bytes a b ha hb

private theorem held {x : BitVec 64} : XHolds ⟨.i64, x⟩ x := by
  rw [XHolds_iff (v := ⟨.i64, x⟩) (show 64 ≤ 64 from Nat.le_refl 64)]
  exact BitVec.setWidth_eq x

private theorem returnWord {w : Arm.ArmState} {y : BitVec 64} (h0 : xreg 0 w = y) :
    ∀ (j : Nat) (v : Clif.Val), ([⟨.i64, y⟩] : List Clif.Val)[j]? = some v → XHolds v (xreg j w) := by
  intro j v h
  cases j with
  | zero => cases Option.some.inj h; rw [h0]; exact held
  | succ j => simp at h

/-- The exact produced artifact refines the uncompounded scalar stack-memory source. -/
theorem backend_correct_probe_off_mem {f : Clif.Function} {k : Nat} {rf : RFunc} {q : MemArtifact}
    (hc : compileMem f k rf = .ok q) {X : ExtSem} {H : ArmHooks}
    {env : Clif.Env} {p : Clif.Program} {base ra : BitVec 64} {s : Arm.ArmState}
    (hent : AbiEntry q.bin base ra s) (hroom : q.af.frameSize + 16 ≤ (spOf s).toNat)
    {cs : Clif.State} {args : List Clif.Val} {syms : String → Option Nat}
    (hentry : ClifEntry f args cs) (harg : ArgsIn f.sig args s)
    (hslots : SlotRel f (spOf s - 16#64 - BitVec.ofNat 64 q.af.frameSize).toNat cs.frame.slots)
    (hmem : MemRel (FrameRecord s) syms cs.mem s) (fuel : Nat) :
    ArmRefines q.bin base ra (ArmStepX X H q.asm) s (Clif.runLoop env p fuel cs) := by
  obtain ⟨_, _, hal, hoff, hok, hs, hslot, hl, hls⟩ := compileMem_spec hc
  obtain ⟨ticks, hret, u, hsp, hu0, hum, hx, hm⟩ := slot_run (X := X) (H := H) hl hls hent hroom hal hoff hok
  let A := (spOf s).toNat - 16 - q.af.frameSize + q.offset
  have hs64 := (spOf s).isLt
  have hA : A < 2 ^ 64 := by dsimp [A]; omega
  have haddr : spOf u + BitVec.ofNat 64 q.offset = BitVec.ofNat 64 A := by
    have e := slotAddr_toNat hsp hroom hoff
    change (spOf u + BitVec.ofNat 64 q.offset).toNat = A at e
    rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hplaces (b : Nat) (hb : cs.frame.slots.lookup q.source.slot = some b) : b + q.source.disp = A := by
    obtain ⟨off, ho, e⟩ := hslots q.source.slot b hb
    rw [hslot] at ho
    cases ho
    rw [e, bodySp_toNat hroom]
    simp only [A, MemArtifact.offset, Nat.add_assoc]
  have hargs := source_word_at hs hentry harg
  have src := source_run hs hentry (env := env) (p := p) hplaces hA hargs fuel
  have hmu : MemRel (FrameRecord s) syms cs.mem u :=
    memAtPrologue hmem fun a ha => hum a fun j hj eq => ha ⟨j, hj, eq⟩
  cases outcome : Clif.runLoop env p fuel cs with
  | outOfFuel | stuck => trivial
  | trapped c => rw [outcome] at src; exact False.elim src
  | returned vals cm =>
    rw [outcome] at src
    cases hk : q.source.kind with
    | load =>
      simp only [SourceEffect, hk] at src
      obtain ⟨raw, hload, rfl, slots, rfl⟩ := src
      refine ⟨ticks, hret, returnWord ?_, ?_⟩
      · rw [hx, hk]
        change Arm.read_mem_bytes 8 (spOf u + BitVec.ofNat 64 q.offset) u = raw
        rw [haddr]
        exact loadWord hmu (by decide) hload
      · rw [hk] at hm
        exact agreeAtReturn hmu slots hm
    | store | roundTrip =>
      simp only [SourceEffect, hk] at src
      obtain ⟨m', hstore, rfl, slots, rfl⟩ := src
      refine ⟨ticks, hret, ?_, ?_⟩
      · first
        | intro j v h; simp at h
        | apply returnWord; rw [hx, hk]; exact hu0
      · rw [hk] at hm
        change (runX (ArmStepX X H q.asm) ticks s).mem =
          (Arm.write_mem_bytes 8 (spOf u + BitVec.ofNat 64 q.offset) (xreg 0 u) u).mem at hm
        rw [haddr, hu0] at hm
        exact agreeAtReturn (storeWord hmu (by decide) hstore) slots hm

end Backend.ProbeOff
