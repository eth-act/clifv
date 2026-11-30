import FV.E2E.I128StackMachine

/-!
# Actual native i128 stack leaf admission

The driver provides the artifact emitted from its native allocator. The checker ties the
original CLIF to the exact saved frame, pair access and returned ABI registers, not to a
legalized surrogate. Normal-return admission rejects overlap with the saved record; the
separate stuck-source checker handles accesses for which CLIF has no defined behavior.
-/

namespace E2E.I128Stack
open Backend Backend.Proof

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  body : Body source.shape.act
  size : Nat
  label : Lbl
  bin : FnBin
  fits : source.offset + 16 ≤ size
  addressFits : source.offset < 4096
  aligned : size % 16 = 0
  lines : fa.lines.toList = .label label :: ProbeOff.leafLines size (body.code source.offset)
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = []

private def addressReg : Line → Option Nat
  | .ins (.mov true (.x r) .sp) none | .ins (.aluImm12 .add true (.x r) .sp _) none => some r
  | _ => none

private def bodyCandidate (k : Action) (r : Nat) (fa : FnAsm) (start : Nat) : Option (Body k) :=
  if hr : Small r then
    match k with
    | .load => some (.load r hr)
    | .store => some (.store r hr)
    | .verify => do
      let q ← addressReg (← fa.lines[start + 2]?)
      if h : Small q ∧ r ≠ q then some (.verify r q hr h.1 h.2) else none
  else none

/-- Check the actual native artifact after allocation and setting-specific frame selection. -/
def check (f : Clif.Function) (size : Nat) (fa : FnAsm) : Option (Checked f fa) := do
  let g ← checkSource f
  let .label label :: _ := fa.lines.toList | none
  let start := 1 + (prologueLines [] size .off).length
  let r ← addressReg (← fa.lines[start]?)
  let body ← bodyCandidate g.shape.act r fa start
  if h : g.offset + 16 ≤ size ∧ g.offset < 4096 ∧ size % 16 = 0 ∧
      fa.lines.toList = .label label :: ProbeOff.leafLines size (body.code g.offset) then
    match he : fa.layout with
    | .ok bin =>
      if ht : bin.relocs = [] ∧ bin.traps = [] then
        some ⟨g, body, size, label, bin, h.1, h.2.1, h.2.2.1, h.2.2.2, he, ht.1, ht.2⟩
      else none
    | .error _ => none
  else none

structure PastSlots (f : Clif.Function) (size : Nat) (fa : FnAsm) where
  source : Source f
  offset : source.offset = size
  body : Body source.shape.act
  label : Lbl
  lines : fa.lines.toList = .label label :: ProbeOff.leafLines size (body.code size)
  bin : FnBin
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = []

def checkPastSlotsArtifact (f : Clif.Function) (size : Nat) (fa : FnAsm) :
    Option (PastSlots f size fa) := do
  let g ← checkPastSlots f
  let .label label :: _ := fa.lines.toList | none
  let start := 1 + (prologueLines [] size .off).length
  let r ← addressReg (← fa.lines[start]?)
  let body ← bodyCandidate g.shape.act r fa start
  if h : g.offset = size ∧ size < 4096 ∧ size % 16 = 0 ∧
      fa.lines.toList = .label label :: ProbeOff.leafLines size (body.code size) then
    match he : fa.layout with
    | .ok bin =>
      if ht : bin.relocs = [] ∧ bin.traps = [] then
        some ⟨g, h.1, body, label, h.2.2.2, bin, he, ht.1, ht.2⟩
      else none
    | .error _ => none
  else none

/-- The ABI uses a pair for a native i128 result, and x0's low byte for a comparison result. -/
def retVals (a : Action) (s : Arm.ArmState) : List Clif.Val :=
  match a with
  | .load => [⟨.i128, word s⟩]
  | .store => []
  | .verify => [⟨.i8, (xreg 0 s).setWidth 8⟩]

def Refines (act : Action) (fb : FnBin) (base ra : BitVec 64)
    (step : Arm.ArmState → Arm.ArmState) (s : Arm.ArmState) : Clif.Outcome → Prop
  | .returned vs cm => ∃ n, ArmRet ra s (runX step n s) ∧ vs = retVals act (runX step n s) ∧
      MemAgree cm (runX step n s)
  | .trapped c => ∃ n, TrapAt fb base c (runX step n s)
  | .stuck _ | .outOfFuel => True

/-- The regular ABI memory relation rules out a live CLIF allocation at this
checked address. Thus the `notrap` access cannot return or trap in CLIF. The
refinement makes no target-execution guarantee for a stuck source. -/
theorem backend_correct_i128_stack_stuck {f : Clif.Function} {size : Nat} {fa : FnAsm}
    (q : PastSlots f size fa) {X : ExtSem} {H : ArmHooks}
    {env : Clif.Env} {p : Clif.Program} {base ra : BitVec 64}
    {s : Arm.ArmState} {cs : Clif.State} {syms : String → Option Nat}
    (hroom : size + 16 ≤ (spOf s).toNat)
    (hentry : ClifEntry f (q.source.shape.act.args (word s)) cs)
    (hslots : SlotRel f (spOf s - 16#64 - BitVec.ofNat 64 size).toNat cs.frame.slots)
    (hmem : MemRel (ProbeOff.FrameRecord s) syms cs.mem s) (fuel : Nat) :
    Refines q.source.shape.act q.bin base ra (ArmStepX X H fa) s (Clif.runLoop env p fuel cs) := by
  let A := (spOf s).toNat - 16
  have hmax := (spOf s).isLt
  have hA : A < 2 ^ 64 := by dsimp [A]; omega
  have ha : BitVec.ofNat 64 A = spOf s - 16#64 := by
    apply BitVec.toNat_inj.mp
    have h := ProbeOff.bodySp_toNat (size := 0) (s := s) (by omega)
    simpa [A, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA] using h.symm
  have invalid (h : cs.mem.valid A 16 = true) : False := by
    apply (hmem.valid A 16 h).2 0 (by decide)
    simpa only [Nat.add_zero] using
      (show ProbeOff.FrameRecord s (BitVec.ofNat 64 A) from ⟨0, by decide, by simpa using ha⟩)
  have place (b : Nat) (hb : cs.frame.slots.lookup q.source.shape.slot = some b) :
      b + q.source.shape.disp = A := by
    obtain ⟨off, ho, e⟩ := hslots q.source.shape.slot b hb
    rw [q.source.layout] at ho
    cases ho
    rw [e, ProbeOff.bodySp_toNat hroom, Nat.add_assoc]
    change (spOf s).toNat - 16 - size + q.source.offset = A
    rw [q.offset]
    dsimp [A]
    omega
  have src := q.source.run (env := env) (p := p) hentry place hA fuel
  cases he : Clif.runLoop env p fuel cs with
  | outOfFuel | stuck => trivial
  | trapped c => rw [he] at src; exact False.elim src
  | returned vs m =>
    rw [he] at src
    exfalso
    cases hk : q.source.shape.act with
    | load =>
      simp only [SourceEffect, hk] at src
      obtain ⟨_, h, _⟩ := src
      unfold Clif.Mem.load at h
      obtain ⟨_, hv, _⟩ := res_bind_eq_ok h
      exact invalid (checkAccess_ok hv)
    | store | verify =>
      simp only [SourceEffect, hk] at src
      obtain ⟨_, h, _⟩ := src
      unfold Clif.Mem.store at h
      obtain ⟨_, hv, _⟩ := res_bind_eq_ok h
      exact invalid (checkAccess_ok hv)

private theorem after_prologue {F : BitVec 64 → Prop} {syms} {m : Clif.Mem}
    {s u : Arm.ArmState} (hm : MemRel F syms m s) (h : ∀ a, ¬ F a → u.mem a = s.mem a) :
    MemRel F syms m u := by
  refine ⟨fun a b ha hb => ?_, hm.valid, hm.symbols⟩
  have hh := (hm.valid a 1 ha).2 0 (by decide)
  simp only [Nat.add_zero] at hh
  rw [← hm.bytes a b ha hb]
  exact h _ hh

private theorem load_word {F : BitVec 64 → Prop} {syms} {m : Clif.Mem} {u : Arm.ArmState}
    (hm : MemRel F syms m u) {A : Nat} {x : BitVec 128} (h : m.load notrapFlags A 16 128 = .ok x) :
    Arm.read_mem_bytes 16 (BitVec.ofNat 64 A) u = x := by
  unfold Clif.Mem.load at h
  obtain ⟨_, hv, hr⟩ := res_bind_eq_ok h
  have hh := checkAccess_ok hv
  change Clif.Res.ofOption _ (m.readBits false A 16 128) = .ok x at hr
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  symm
  exact readBits_getLsbD_eq (res_ofOption_ok hr) (hm.valid A 16 hh).1
    (fun i hi b hb => hm.bytes _ b (valid_sub hh hi) hb) j

private theorem store_word {F : BitVec 64 → Prop} {syms} {m m' : Clif.Mem} {u : Arm.ArmState}
    (hm : MemRel F syms m u) {A : Nat} {x : BitVec 128} (h : m.store notrapFlags A 16 x = .ok m') :
    MemRel F syms m' (Arm.write_mem_bytes 16 (BitVec.ofNat 64 A) x u) := by
  unfold Clif.Mem.store at h
  obtain ⟨_, hv, h⟩ := res_bind_eq_ok h
  obtain ⟨_, _, h⟩ := res_bind_eq_ok h
  have hh := (hm.valid A 16 (checkAccess_ok hv)).1
  change Clif.Res.ok (m.writeBits false A 16 x) = .ok m' at h
  cases h
  refine ⟨fun a b ha hb => ?_, hm.valid, hm.symbols⟩
  have h64 := (hm.valid a 1 ha).1
  rw [read_mem_write_mem_bytes x u hh (by omega)]
  rw [Backend.Proof.writeBits_bytes] at hb
  split at hb <;> rename_i hk
  · rw [ite_eq_left hk]; exact Option.some.inj hb
  · rw [ite_eq_right hk]; exact hm.bytes a b ha hb

private theorem finish_mem {F : BitVec 64 → Prop} {syms} {m : Clif.Mem} {u v : Arm.ArmState}
    (hm : MemRel F syms m u) (slots : List Nat) (h : v.mem = u.mem) :
    MemAgree (m.free slots).leave v :=
  memAgree_of (memRel_leave (memRel_free hm slots)) (fun a _ => congrFun h a)

/-- The admitted artifact refines the uncompounded CLIF using the native i128 register pair.
`SlotRel` and `MemRel` are the usual slot placement and live-byte hypotheses; the machine-side
16-byte no-wrap and frame separation are proved from the receipt and available stack. -/
theorem backend_correct_i128_stack {f : Clif.Function} {fa : FnAsm} (q : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {env : Clif.Env} {p : Clif.Program} {base ra : BitVec 64}
    {s : Arm.ArmState} {cs : Clif.State} {syms : String → Option Nat}
    (hent : AbiEntry q.bin base ra s) (hroom : q.size + 16 ≤ (spOf s).toNat)
    (hentry : ClifEntry f (q.source.shape.act.args (word s)) cs)
    (hslots : SlotRel f (spOf s - 16#64 - BitVec.ofNat 64 q.size).toNat cs.frame.slots)
    (hmem : MemRel (ProbeOff.FrameRecord s) syms cs.mem s) (fuel : Nat) :
    Refines q.source.shape.act q.bin base ra (ArmStepX X H fa) s (Clif.runLoop env p fuel cs) := by
  obtain ⟨ticks, hret, u, hsp, hw, hum, hx, hm⟩ :=
    q.body.run (X := X) (H := H) q.layout q.lines hent hroom q.aligned q.fits q.addressFits
  let A := (spOf s).toNat - 16 - q.size + q.source.offset
  have hmax := (spOf s).isLt
  have hfit := q.fits
  have hA : A < 2 ^ 64 := by dsimp [A]; omega
  have haddr : spOf u + BitVec.ofNat 64 q.source.offset = BitVec.ofNat 64 A := by
    have e := ProbeOff.slotAddr_toNat hsp hroom (show q.source.offset + 8 ≤ q.size by omega)
    change (spOf u + BitVec.ofNat 64 q.source.offset).toNat = A at e
    rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have place (b : Nat) (hb : cs.frame.slots.lookup q.source.shape.slot = some b) : b + q.source.shape.disp = A := by
    obtain ⟨off, ho, e⟩ := hslots q.source.shape.slot b hb
    rw [q.source.layout] at ho
    cases ho
    rw [e, ProbeOff.bodySp_toNat hroom]
    simp only [A, Source.offset, Nat.add_assoc]
  have src := q.source.run (env := env) (p := p) hentry place hA fuel
  have mu := after_prologue hmem hum
  cases he : Clif.runLoop env p fuel cs with
  | outOfFuel | stuck => trivial
  | trapped c => rw [he] at src; exact False.elim src
  | returned vs m =>
    rw [he] at src
    cases hk : q.source.shape.act with
    | load =>
      simp only [SourceEffect, hk] at src
      obtain ⟨x, hload, rfl, slots, rfl⟩ := src
      refine ⟨ticks, hret, ?_, ?_⟩
      · rw [retVals, ← load_word mu hload, hx, hk]
        have eq : Arm.read_mem_bytes 16 (BitVec.ofNat 64 A) u = postWord .load q.source.offset u := by
          change _ = Arm.read_mem_bytes 16 (spOf u + BitVec.ofNat 64 q.source.offset) u
          rw [haddr]
        rw [eq]
      · rw [hk] at hm
        exact finish_mem mu slots hm
    | store | verify =>
      simp only [SourceEffect, hk] at src
      obtain ⟨m', hstore, rfl, slots, rfl⟩ := src
      refine ⟨ticks, hret, ?_, ?_⟩
      · first
        | rfl
        | have eq := congrArg (fun w : BitVec 128 => w.extractLsb' 0 64) hx
          rw [hk] at eq
          simp only [word, postWord, BitVec.extractLsb'_append_eq_right] at eq
          simp [retVals, eq, Clif.Ty.width]
      · rw [hk] at hm
        change (runX (ArmStepX X H fa) ticks s).mem =
          (Arm.write_mem_bytes 16 (spOf u + BitVec.ofNat 64 q.source.offset) (word u) u).mem at hm
        rw [haddr, hw] at hm
        exact finish_mem (store_word mu hstore) slots hm

end E2E.I128Stack
