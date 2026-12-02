import FV.Backend.Proof.IselFloatSelect
import FV.Backend.Proof.NativeQSelect
import FV.E2E.NativeQABI

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- The scalar semantics is unchanged outside the native Q select. -/
def withQSelect (base : Sem) : Sem
  | .vecCSel d n m c, us, w => qSelectSem (.vecCSel d n m c) us w
  | i, us, w => base i us w

/-- Dispatch the internal branch diamond through its branch-aware runner. -/
def execWithQSelect (ctx : FnCtx) (env : Env) : MInst → Arm.ArmState → Option Arm.ArmState
  | .vecCSel d n m c => execQSelectInst env (.vecCSel d n m c)
  | i => execMInst ctx env i

theorem withQSelect_refines_q (F : BitVec 64 → Prop) (base : Sem) :
    QSelectRefines F (withQSelect base) := by
  intro d n m ca cb c a b w
  exact ⟨w, rfl, SameWorld.refl _ _⟩

theorem withQSelect_refines {F : BitVec 64 → Prop} {base : Sem} (hbase : Refines F base) :
    Refines F (withQSelect base) := by
  intro i us w outs w' ctl h
  cases i
  all_goals first | exact hbase _ _ _ _ _ h | simp [ispec, ispecFP] at h

theorem os_withQSelect (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (base : Sem)
    (d n m : Nat) (c : Cond) :
    OperandsSound F (execWithQSelect ctx env) (withQSelect base)
      (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) c) := by
  intro check wh ops regs i' s w outs w' hops hst hasg hw ha herr hsem
  obtain ⟨t, he, hW, hF, hD, hO, hC⟩ := os_qSelect F env d n m c
    check wh ops regs i' s w outs w' hops hst hasg hw ha herr hsem
  refine ⟨t, ?_, hW, hF, hD, hO, hC⟩
  cases i'
  all_goals first | exact he | simp [execQSelectInst] at he

/-- A single semantics for the native movement body: guarded Q memory,
bit-exact Q select, and the original semantics for other operations. -/
noncomputable def nativeQSem (F Rd : BitVec 64 → Prop) (ctx : FnCtx) (base : Sem) : Sem :=
  withQMem F Rd ctx (withQSelect base)

theorem nativeQSem_refines {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (hb : Refines F base) :
    Refines F (nativeQSem F Rd ctx base) ∧
      QLoadRefines Rd F ctx.slotBase (nativeQSem F Rd ctx base) ∧
      QStoreRefines F ctx.slotBase (nativeQSem F Rd ctx base) ∧
      QSelectRefines F (nativeQSem F Rd ctx base) := by
  obtain ⟨hl, hs⟩ := withQMem_refines F Rd ctx (withQSelect base)
  exact ⟨withQMem_refines_base (withQSelect_refines hb), hl, hs, withQSelect_refines_q F base⟩

/-- Alias resolution and preparation can use the existing driver contract
after adding Q select. The internal diamond does not target VCode labels. -/
theorem withQSelect_driver {base : Sem} (hb : Driver.DriverSem base) :
    Driver.DriverSem (withQSelect base) := by
  refine ⟨⟨hb.jump, ?_, ?_⟩, hb.args⟩
  · intro g gn hg i
    cases i
    all_goals try exact hb.rename g gn hg _
    case vecCSel =>
      funext us w
      cases us with
      | nil => rfl
      | cons a tail =>
        cases tail with
        | nil => rfl
        | cons b rest => cases rest <;> rfl
  · intro i ls i' h
    rcases setTargets_cases h with ⟨_, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _, _⟩
    all_goals exact hb.retarget _ _ _ h

/-- The common native model satisfies the typed driver's structural laws. -/
theorem nativeQSem_driver {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (hb : Driver.DriverSem base) : Driver.DriverSem (nativeQSem F Rd ctx base) :=
  withQMem_driver (withQSelect_driver hb)

/-- Mixed scalar/vector argument setup uses one memory model in the native
driver; scalar access results and footprints are not weakened. -/
theorem nativeQSem_scalarMem {F Rd Rdf : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat}
    (hm : MemRefines F ctx.slotBase syms base) (hf : MemRefinesFP Rdf F ctx.slotBase base) :
    MemRefines F ctx.slotBase syms (nativeQSem F Rd ctx base) ∧
      MemRefinesFP Rdf F ctx.slotBase (nativeQSem F Rd ctx base) := by
  have hm' : MemRefines F ctx.slotBase syms (withQSelect base) := hm
  have hf' : MemRefinesFP Rdf F ctx.slotBase (withQSelect base) := hf
  exact ⟨withQMem_memRefines hm', withQMem_memRefinesFP hf'⟩

/-- Execute the checked mixed ABI entry in the same VCode semantics as the
native statement contracts. -/
theorem nativeQEntry_steps {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefines F ctx.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F ctx.slotBase base)
    {f : Clif.Function} {lctx : Ctx} {rename : Reg → Reg} {vc : VCode}
    {args : List Clif.Val} {locs : List ArgLoc} {area : Nat}
    (dests : List Nat) (pins : List (Reg × Reg)) (ρ : Nat → CV) (w : Arm.ArmState)
    (h : NativeQArgsAtEntry F f.sig args w)
    (hr : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hd : Driver.DriverSem base)
    (hcheck : nativeEntryStaticB f lctx rename vc locs area dests pins = true) :
    let rows := nativeStackSchedule dests locs args
    ∃ ops w', (MInst.args pins).operands = .ok ops ∧ SameWorld F w' w ∧
      Star (VStep vc (nativeQSem F Rd ctx base)) (.run ⟨0, 0, ρ, w⟩)
        (.run ⟨0, 1 + rows.length, rows.foldl (fun file (q, _) => upd file q.dst (q.payload w))
          (vdefUpd ops (pins.map fun p => regVal w p.2) ρ), w'⟩) :=
  nativeEntrySchedule_steps (base := withQSelect base) hM hFP dests pins ρ w h hr
    (withQSelect_driver hd) hcheck

/-- Run the mixed ABI entry and establish the value relation needed to
simulate the first source statement. -/
theorem nativeQEntry_held_steps {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hM : MemRefines F ctx.slotBase syms base)
    (hFP : MemRefinesFP (fun _ => True) F ctx.slotBase base)
    {f : Clif.Function} {lctx : Ctx} {rename : Reg → Reg} {vc : VCode}
    {args : List Clif.Val} {locs : List ArgLoc} {area : Nat}
    {dests : List Nat} {pins : List (Reg × Reg)} {ρ : Nat → CV} {w : Arm.ArmState}
    {fr : Clif.Frame} (hregs : Clif.Regs.empty.setMany dests args = some fr.regs)
    (h : NativeQArgsAtEntry F f.sig args w)
    (hr : ∀ (q : NativeStackArg) (v : Clif.Val), (q, v) ∈ nativeStackSchedule dests locs args →
      q.bytes = 16 → ∀ k < 16, Rd (q.addr w + BitVec.ofNat 64 k))
    (hd : Driver.DriverSem base)
    (hcheck : nativeEntryStaticB f lctx rename vc locs area dests pins = true) :
    ∃ ρ' w', ValsHeld fr ρ' ∧ SameWorld F w' w ∧
      Star (VStep vc (nativeQSem F Rd ctx base)) (.run ⟨0, 0, ρ, w⟩)
        (.run ⟨0, 1 + (nativeStackSchedule dests locs args).length, ρ', w'⟩) := by
  obtain ⟨ops, w', hop, hw, hstep⟩ :=
    nativeQEntry_steps hM hFP dests pins ρ w h hr hd hcheck
  exact ⟨_, w', nativeEntryValsHeld h hcheck hop hregs, hw, hstep⟩

private theorem assignedQLoad_notSelect {d : Nat} {am : AMode} {fl : Clif.MemFlags}
    {regs : Array Reg} {rd rn rm : Reg} {cond : Cond}
    (h : (MInst.load .fpuLoad128 (.vreg d .float) am fl).assign regs =
      .ok (.vecCSel rd rn rm cond)) : False := by
  simp only [MInst.assign, MInst.visitOperands, StateT.run_bind, StateT.run_pure] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h <;> try contradiction
  rename_i he _
  repeat' split at he <;> try contradiction
  cases he
  cases h

private theorem assignedQStore_notSelect {d : Nat} {am : AMode} {fl : Clif.MemFlags}
    {regs : Array Reg} {rd rn rm : Reg} {cond : Cond}
    (h : (MInst.store .fpuStore128 (.vreg d .float) am fl).assign regs =
      .ok (.vecCSel rd rn rm cond)) : False := by
  simp only [MInst.assign, MInst.visitOperands, StateT.run_bind, StateT.run_pure] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h <;> try contradiction
  rename_i he _
  repeat' split at he <;> try contradiction
  cases he
  cases h

/-- The same allocated executor handles both native Q loads/stores and Q
select diamonds without treating any allocated memory instruction as select. -/
theorem os_nativeQSem_load {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} {base : Sem}
    (d : Nat) (am : AMode) (fl : Clif.MemFlags) :
    OperandsSound F (execWithQSelect ctx env) (nativeQSem F Rd ctx base)
      (.load .fpuLoad128 (.vreg d .float) am fl) := by
  intro check wh ops regs i' s w outs w' hops hst hasg hw ha herr hsem
  obtain ⟨t, he, hW, hF, hD, hO, hC⟩ := os_withQMem_load
    (base := withQSelect base) d am fl check wh ops regs i' s w outs w'
      hops hst hasg hw ha herr hsem
  refine ⟨t, ?_, hW, hF, hD, hO, hC⟩
  cases i'
  all_goals first | exact he | exact False.elim (assignedQLoad_notSelect hasg)

theorem os_nativeQSem_store {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} {base : Sem}
    (d : Nat) (am : AMode) (fl : Clif.MemFlags) :
    OperandsSound F (execWithQSelect ctx env) (nativeQSem F Rd ctx base)
      (.store .fpuStore128 (.vreg d .float) am fl) := by
  intro check wh ops regs i' s w outs w' hops hst hasg hw ha herr hsem
  obtain ⟨t, he, hW, hF, hD, hO, hC⟩ := os_withQMem_store
    (base := withQSelect base) d am fl check wh ops regs i' s w outs w'
      hops hst hasg hw ha herr hsem
  refine ⟨t, ?_, hW, hF, hD, hO, hC⟩
  cases i'
  all_goals first | exact he | exact False.elim (assignedQStore_notSelect hasg)

theorem os_nativeQSem_select {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} {base : Sem}
    (d n m : Nat) (c : Cond) :
    OperandsSound F (execWithQSelect ctx env) (nativeQSem F Rd ctx base)
      (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) c) :=
  os_withQSelect F ctx env base d n m c

/-- The direct 64-bit nonzero condition does not require scalar-only
context invariants. This is the emitted condition for a plain i64 input. -/
theorem nativeNotZero64_cond {F : BitVec 64 → Prop} {isem : Sem} {ctx : Ctx}
    {st st' : LState} {x : Nat} (ht : ctx.valueType? x = some (.int 64))
    (hx : x < st.nextVreg) (hf : Frag st st' []) :
    CondCode F isem ctx st st' (.data 123 1 [.reg (.vreg x .int), .data 93 1 []])
      (fun fr b => ∃ v, fr.regs x = some v ∧ b = Clif.Sem.truthy v.bits) := by
  refine CondCode.notZero (ms := []) (i := 1) (sz := .size64) rfl hf
    (Nat.lt_of_lt_of_le hx hf.mono) ?_
  rintro fr ρ b hh hdf ⟨v, hv, rfl⟩
  refine ⟨UsesLo.nil _ _, .inr (by simp [hv]), fun w => Runs.nil ?_⟩
  have hty := vholds_ty hdf ht hv
  obtain ⟨vty, vb⟩ := v
  cases vty <;> simp [CTy.ofClif] at hty
  rw [opnd64_vholds (hh x _ hv)]
  rfl

/-- Check a direct i64 condition receipt, including the exact register, the
absence of emitted instructions, and the allocation watermark. -/
def nativeNotZero64B (ctx : Ctx) (st st' : LState) (x : Nat) (v : V) : Bool :=
  match v with
  | .data 123 1 [.reg (.vreg d .int), .data 93 1 []] =>
    (d == x) && decide (ctx.valueType? x = some (.int 64)) &&
      decide (x < st.nextVreg) && decide (st.nextVreg ≤ st'.nextVreg) &&
      decide (st'.emitted = st.emitted)
  | _ => false

theorem nativeNotZero64B_sound {F : BitVec 64 → Prop} {isem : Sem}
    {ctx : Ctx} {st st' : LState} {x : Nat} {v : V}
    (h : nativeNotZero64B ctx st st' x v = true) :
    CondCode F isem ctx st st' v
      (fun fr b => ∃ cv, fr.regs x = some cv ∧ b = Clif.Sem.truthy cv.bits) := by
  unfold nativeNotZero64B at h
  split at h
  · rename_i d
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ht⟩, hx⟩, hm⟩, he⟩ := h
    exact nativeNotZero64_cond ht hx ⟨by simpa using he, hm, by simp⟩
  · cases h

/-- Validate the complete selector output for a direct i32 or i64 condition.
The selected code must compare the actual input against zero and select the
two source registers in order. -/
def nativeSelectDirectB (sz : OperandSize) (ctx : Ctx) (st st' : LState) (c x y : Nat) (out : V) : Bool :=
  let d := st.nextVreg
  match out with
  | .regsVec [[.vreg dst .float]] =>
    (dst == d) && decide (ctx.valueType? c = some (.int sz.bits)) &&
      decide (c < d ∧ x < d ∧ y < d) &&
      decide (st'.nextVreg = d + 1) &&
      decide (st'.emitted = st.emitted ++
        #[cmpXzr sz c, .vecCSel (.vreg d .float) (.vreg x .float) (.vreg y .float) .ne])
  | _ => false

/-- The checked direct integer vector select receipt implies the source statement
contract, without a separate assumption about condition compilation. -/
theorem nativeSelectDirectB_sound {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {lctx : Ctx}
    {st st' : LState} {c x y : Nat} {out : V} {sh : Clif.VShape} {results : List Nat}
    (hb : Refines F base) (hMR : MRStable F MR)
    {sz : OperandSize} (hcheck : nativeSelectDirectB sz lctx st st' c x y out = true) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOk (nativeQSem F Rd ctx base) MR env p lctx
        (.select (.vec sh) c x y) results st rss st' ms := by
  unfold nativeSelectDirectB at hcheck
  split at hcheck
  · rename_i d
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨rfl, ht⟩, hc, hx, hy⟩, hn⟩, he⟩ := hcheck
    obtain ⟨hR, _, _, hQ⟩ := nativeQSem_refines (Rd := Rd) (ctx := ctx) hb
    let i := match sz with | .size32 => 0 | .size64 => 1
    have hi : OperandSize.ofIdx? i = some sz := by cases sz <;> rfl
    have hcond : CondCode F (nativeQSem F Rd ctx base) lctx st st
        (.data 123 1 [.reg (.vreg c .int), .data 93 i []])
        (fun fr b => ∃ v, fr.regs c = some v ∧ b = Clif.Sem.truthy v.bits) := by
      refine CondCode.notZero hi (Frag.nil _) hc ?_
      rintro fr ρ b hh hdf ⟨v, hv, rfl⟩
      refine ⟨UsesLo.nil _ _, .inr (by simp [hv]), fun w => Runs.nil ?_⟩
      have hty := vholds_ty hdf ht hv
      obtain ⟨vty, vb⟩ := v
      cases sz <;> cases vty <;> simp [CTy.ofClif, OperandSize.bits] at hty
      · rw [opnd32_setWidth]
        exact congrArg (fun x : BitVec 32 => x != 0) (hh c _ hv)
      · rw [opnd64_vholds (hh c _ hv)]
        rfl
    have hflag : CondFlag cmpXzr (.data 123 1 [.reg (.vreg c .int), .data 93 i []])
        (cmpXzr sz c) .ne := Or.inr (Or.inl ⟨c, i, sz, rfl, hi, rfl, rfl⟩)
    obtain ⟨_, ms, hf, hsem⟩ := condCode_qselect hR hQ hcond hflag
      (ca := .float) (cb := .float) hx hy
    have hem : st'.emitted = st.emitted ++ ms.toArray := by
      rw [he, ← hf.emitted]
      rfl
    refine ⟨ms, _, hem, rfl, lowerInstOk_runs_c hMR (by omega) ?_ rfl ?_⟩
    · intro i hi r hr
      have hd := hf.defs i hi r hr
      simpa [LState.emit, LState.fresh, hn] using hd
    · intro fr cm ρ w vals cm' _ hh hdf ho
      obtain ⟨cv, a, b, hcv, hxa, hyb, rfl, rfl⟩ := evalInst_select_ok ho
      have hxv := getAs_ok hxa
      have hyv := getAs_ok hyb
      obtain ⟨hu, hr⟩ := hsem fr ρ _ hh hdf ⟨cv, hcv, rfl⟩ (by simp [hxv]) (by simp [hyv])
      exact ⟨rfl, hu, .inl (Nat.le_refl _), _, rfl, (hr w).imp fun ρ' _ _ h => by
        rw [h]
        unfold Clif.Sem.select
        split <;> first | exact hh _ _ hxv | exact hh _ _ hyv⟩
  · cases hcheck

/-- The checked direct select executes in its actual VCode block and leaves
the full selected source value in the virtual result register. -/
theorem nativeSelectDirect_steps {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {lctx : Ctx}
    {st st' : LState} {c x y : Nat} {out : V} {sh : Clif.VShape} {results : List Nat}
    (hb : Refines F base) (hMR : MRStable F MR)
    {sz : OperandSize} (hcheck : nativeSelectDirectB sz lctx st st' c x y out = true)
    (hempty : st.emitted = #[]) {vc : VCode} {b k : Nat} {vb : VBlock}
    (hblock : vc.blocks[b]? = some vb) (hfrag : qMemFragmentB vb k st'.emitted = true)
    {fr : Clif.Frame} {cm : Clif.Mem} {ρ : Nat → CV} {w : Arm.ArmState}
    (hf : fr.func = lctx.func) (hv : ValsHeld fr ρ) (hd : DFGCons lctx fr)
    (hm : MR fr.slots cm w) {vals : List Clif.Val} {cm' : Clif.Mem}
    (hs : instOutcome env p fr cm (.select (.vec sh) c x y) = .ok (vals, cm')) :
    ∃ rss ρ' w', out = .regsVec rss ∧
      Star (VStep vc (nativeQSem F Rd ctx base)) (.run ⟨b, k, ρ, w⟩)
        (.run ⟨b, k + st'.emitted.size, ρ', w'⟩) ∧
      (results = [] ∨ ResultsHeld st.nextVreg fr rss vals ρ') ∧ MR fr.slots cm' w' := by
  obtain ⟨ms, rss, hemit, hout, hinst⟩ :=
    nativeSelectDirectB_sound (Rd := Rd) (ctx := ctx) (env := env) (p := p)
      (sh := sh) (results := results) hb hMR hcheck
  obtain ⟨ρ', w', hsteps, hres, hmem⟩ :=
    qMemFragment_steps (LowerInstOk.toR (Rd := fun _ => True) hinst) hemit hempty
      hblock hfrag hf hv hd hm (fun _ _ _ => trivial) hs
  exact ⟨rss, ρ', w', hout, by simpa [hemit, hempty] using hsteps, hres, hmem⟩

/-- Check the indexed instruction against the actual selector output. -/
def nativeSelectRunB (lctx : Ctx) (ii : Nat) (st st' : LState) (out : V) : Bool :=
  match lctx.insts[ii]?.bind (·.clif) with
  | some (.select (.vec _) c x y) =>
    nativeSelectDirectB .size32 lctx st st' c x y out ||
      nativeSelectDirectB .size64 lctx st st' c x y out
  | _ => false

theorem nativeSelectRunB_sound {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {lctx : Ctx}
    {st st' : LState} {ii : Nat} {out : V} {info : IInfo}
    (hb : Refines F base) (hMR : MRStable F MR)
    (hi : lctx.insts[ii]? = some info)
    (hc : nativeSelectRunB lctx ii st st' out = true) :
    ∃ inst ms rss, info.clif = some inst ∧
      st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOk (nativeQSem F Rd ctx base) MR env p lctx inst info.results st rss st' ms := by
  unfold nativeSelectRunB at hc
  rw [hi] at hc
  simp only [Option.bind_some] at hc
  split at hc
  · rename_i sh c x y h
    have go (sz : OperandSize) (hs : nativeSelectDirectB sz lctx st st' c x y out = true) :=
      nativeSelectDirectB_sound (Rd := Rd) (ctx := ctx) (env := env) (p := p)
        (sh := sh) (results := info.results) hb hMR hs
    simp only [Bool.or_eq_true] at hc
    obtain ⟨ms, rss, he, ho, hs⟩ := hc.elim (go .size32) (go .size64)
    exact ⟨_, ms, rss, h, he, ho, hs⟩
  · cases hc

/-- Check the pinned no-code vector bitcast result. Big-endian casts can
permute bytes and are not covered by this identity receipt. -/
def nativeBitcastB (fl : Clif.MemFlags) (x : Nat) (st st' : LState) (out : V) : Bool :=
  match out with
  | .regsVec [[.vreg r .float]] =>
    (r == x) && decide (fl.endianness ≠ some .big) &&
      decide (st'.nextVreg = st.nextVreg) && decide (st'.emitted = st.emitted)
  | _ => false

theorem nativeBitcastB_sound {isem : Sem} {MR : MemRelT} {env : Clif.Env}
    {p : Clif.Program} {ctx : Ctx} {results : List Nat} {st st' : LState}
    {sh : Clif.VShape} {fl : Clif.MemFlags} {x : Nat} {out : V}
    (hc : nativeBitcastB fl x st st' out = true) :
    st'.emitted = st.emitted ∧ out = .regsVec [[.vreg x .float]] ∧
      LowerInstOk isem MR env p ctx (.bitcast (.vec sh) fl x) results st
        [[.vreg x .float]] st' [] := by
  unfold nativeBitcastB at hc
  split at hc
  · rename_i r
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hrx, hend⟩, hn⟩, he⟩ := hc
    subst r
    refine ⟨he, rfl, hn.symm ▸ Nat.le_refl _, by simp, ?_⟩
    intro fr cm ρ w _ hv _ hmr
    split
    · rename_i vals cm' ho
      change Clif.evalInst fr cm (.bitcast (.vec sh) fl x) = .ok (vals, cm') at ho
      simp only [Clif.evalInst] at ho
      cases hx : fr.get x with
      | ok a =>
        rw [hx] at ho
        simp only [bind, Clif.Res.bind] at ho
        split at ho
        · rename_i hw
          simp only [pure, Clif.Res.ok.injEq, Prod.mk.injEq] at ho
          obtain ⟨rfl, rfl⟩ := ho
          have hr : fr.regs x = some a := by
            unfold Clif.Frame.get at hx
            cases hreg : fr.regs x <;> simp [hreg, Clif.Res.ofOption] at hx
            rw [hx]
          have castBits {n m : Nat} (e : n = m) (b : BitVec n) :
              Clif.Vec.bitcastLE e b = e ▸ b := by
            subst m
            rfl
          have hbits : Clif.Sem.bitcast hw fl.endianness a.bits = hw ▸ a.bits := by
            cases h : fl.endianness with
            | none => exact castBits hw _
            | some e =>
              cases e
              · exact castBits hw _
              · exact (hend h).elim
          rw [hbits]
          refine ⟨by simp [UsesOk], ρ, w, rfl, .inr ⟨rfl, ?_⟩, hmr⟩
          intro j rs v hrs hval
          match j, hrs, hval with
          | 0, hrs, hval =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hrs hval
            subst hrs; subst hval
            exact ⟨x, .float, rfl, .inr (by simp [hr]), vholds_cast hw (hv x a hr)⟩
          | _ + 1, hrs, _ => simp at hrs
        · cases ho
      | trap _ => rw [hx] at ho; cases ho
      | stuck _ => rw [hx] at ho; cases ho
    · simp [explicitTrapInst]
    · trivial
  · cases hc

/-- Shared contract for checked native memory, direct select, and
register-identity bitcast, in the same virtual machine semantics. -/
theorem nativeQStmt_sound {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hb : Refines F base)
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {lctx : Ctx}
    (hMR : MRStable F MR) (hctx : nativeQCtxCheck f lctx = true)
    (hMRo : MemRelOk F ctx.slotBase syms f MR)
    {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : lctx.insts[ii]? = some info) (hic : info.clif = some inst)
    {st st' : LState} {tr : List Isle.RuleId} {out : V}
    (hvb : ValsBelow lctx st)
    (hrun : qMemTraceB lctx inst tr = true →
      runTerm lctx "lower" [.inst ii] st = .ok (some out, st', tr))
    (hc : qMemTraceB lctx inst tr = true ∨ nativeSelectRunB lctx ii st st' out = true ∨
      ∃ sh fl x, inst = .bitcast (.vec sh) fl x ∧ nativeBitcastB fl x st st' out = true) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd (nativeQSem F Rd ctx base) MR env p lctx inst info.results st rss st' ms := by
  rcases hc with hc | hc | ⟨sh, fl, x, rfl, hc⟩
  · exact qMemRun_guarded (withQSelect_refines hb) hMR hctx hMRo hi hic hvb hc (hrun hc)
  · obtain ⟨inst', ms, rss, hi', he, ho, hs⟩ :=
      nativeSelectRunB_sound (Rd := Rd) (ctx := ctx) (env := env) (p := p) hb hMR hi hc
    rw [hic] at hi'
    cases hi'
    exact ⟨ms, rss, he, ho, hs.toR⟩
  · obtain ⟨he, ho, hs⟩ :=
      nativeBitcastB_sound (isem := nativeQSem F Rd ctx base) (MR := MR) (env := env)
        (p := p) (ctx := lctx) (sh := sh) (results := info.results) hc
    exact ⟨[], _, by simpa using he, ho, hs.toR⟩

/-- Execute a checked native statement at its certified VCode offset. -/
theorem nativeQStmt_steps {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hb : Refines F base)
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {f : Clif.Function} {lctx : Ctx}
    (hMR : MRStable F MR) (hctx : nativeQCtxCheck f lctx = true)
    (hMRo : MemRelOk F ctx.slotBase syms f MR)
    {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : lctx.insts[ii]? = some info) (hic : info.clif = some inst)
    {st st' : LState} {tr : List Isle.RuleId} {out : V} (hvb : ValsBelow lctx st)
    (hrun : runTerm lctx "lower" [.inst ii] st = .ok (some out, st', tr))
    (hc : qMemTraceB lctx inst tr = true ∨ nativeSelectRunB lctx ii st st' out = true ∨
      ∃ sh fl x, inst = .bitcast (.vec sh) fl x ∧ nativeBitcastB fl x st st' out = true)
    (hempty : st.emitted = #[]) {vc : VCode} {b k : Nat} {vb : VBlock}
    (hblock : vc.blocks[b]? = some vb) (hfrag : qMemFragmentB vb k st'.emitted = true)
    {fr : Clif.Frame} {cm : Clif.Mem} {ρ : Nat → CV} {w : Arm.ArmState}
    (hf : fr.func = lctx.func) (hv : ValsHeld fr ρ) (hd : DFGCons lctx fr)
    (hm : MR fr.slots cm w) (hr : InitIn Rd cm) {vals : List Clif.Val} {cm' : Clif.Mem}
    (hs : instOutcome env p fr cm inst = .ok (vals, cm')) :
    ∃ rss ρ' w', out = .regsVec rss ∧
      Star (VStep vc (nativeQSem F Rd ctx base)) (.run ⟨b, k, ρ, w⟩)
        (.run ⟨b, k + st'.emitted.size, ρ', w'⟩) ∧
      (info.results = [] ∨ ResultsHeld st.nextVreg fr rss vals ρ') ∧ MR fr.slots cm' w' := by
  obtain ⟨ms, rss, he, ho, hok⟩ :=
    nativeQStmt_sound (Rd := Rd) (env := env) (p := p) hb hMR hctx hMRo hi hic hvb (fun _ => hrun) hc
  obtain ⟨ρ', w', hsteps, hres, hmem⟩ :=
    qMemFragment_steps hok he hempty hblock hfrag hf hv hd hm hr hs
  exact ⟨rss, ρ', w', ho, by simpa [he, hempty] using hsteps, hres, hmem⟩

/-- Execute renamed native code, carrying the result relation back through
the virtual register map. Fresh definitions cannot overwrite a live alias. -/
theorem nativeQFragment_rename_steps {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {lctx : Ctx}
    {inst : Clif.Inst} {results : List Nat} {st st' : LState}
    {rss : List (List Reg)} {ms : List MInst}
    (hok : LowerInstOkR Rd (nativeQSem F Rd ctx base) MR env p lctx inst results st rss st' ms)
    (hdsem : Driver.DriverSem base) {g : Reg → Reg} {gn : Nat → Nat}
    (hg : Driver.VRenaming g gn) (htemp : ∀ d, st.nextVreg ≤ d → gn d = d)
    {vc : VCode} {b k : Nat} {vb : VBlock} (hblock : vc.blocks[b]? = some vb)
    (hfrag : qMemFragmentB vb k ((ms.map (·.mapRegs g)).toArray) = true)
    {fr : Clif.Frame} {cm : Clif.Mem} {ρ : Nat → CV} {w : Arm.ArmState}
    (hf : fr.func = lctx.func) (hv : ValsHeld fr (ρ ∘ gn)) (hd : DFGCons lctx fr)
    (hno : ∀ x, (fr.regs x).isSome → ¬ (st.nextVreg ≤ gn x ∧ gn x < st'.nextVreg))
    (hm : MR fr.slots cm w) (hr : InitIn Rd cm) {vals : List Clif.Val} {cm' : Clif.Mem}
    (hs : instOutcome env p fr cm inst = .ok (vals, cm')) :
    ∃ ρ' w', Star (VStep vc (nativeQSem F Rd ctx base)) (.run ⟨b, k, ρ, w⟩)
        (.run ⟨b, k + ms.length, ρ', w'⟩) ∧
      ValsHeld fr (ρ' ∘ gn) ∧
      (results = [] ∨ ResultsHeld st.nextVreg fr rss vals (ρ' ∘ gn)) ∧ MR fr.slots cm' w' := by
  let D := fun n => st.nextVreg ≤ n ∧ n < st'.nextVreg
  have hclass (u : Nat) (hu : st.nextVreg ≤ u ∨ (fr.regs u).isSome) : D u ∨ ¬ D (gn u) := by
    rcases hu with hu | hu
    · by_cases ht : u < st'.nextVreg
      · exact Or.inl ⟨hu, ht⟩
      · exact Or.inr fun hh => ht (htemp u hu ▸ hh.2)
    · exact Or.inr (hno u hu)
  have hrun := hok.run fr cm (ρ ∘ gn) w hf hv hd hm hr
  rw [hs] at hrun
  obtain ⟨hu, ρ₀', w', hseq, hres, hmem⟩ := hrun
  obtain ⟨ρ', hseq', hag⟩ := (Driver.seqRun_rename (ρ₀ := ρ ∘ gn) (ρ := ρ) (w := w)
    hg ((nativeQSem_driver hdsem).rename g gn hg) (D := D) (fun d h => htemp d h.1)
    hok.defs (fun i hi u huu => hclass u (hu i hi u huu)) (fun _ _ => rfl)).1 hseq
  obtain ⟨hseg, hlt⟩ := qMemFragmentB_sound hfrag
  have hstar := Driver.seqRun_fall_star hblock (by simpa [Driver.SegAt] using hseg)
    (by simpa using hlt) hseq'
  refine ⟨ρ', w', by simpa using hstar, ?_, ?_, hmem⟩
  · intro x v hx
    have hsx : (fr.regs x).isSome := by simp [hx]
    have hxD : ¬ D x := by
      intro hh
      exact hno x hsx (by rw [htemp x hh.1]; exact hh)
    have he := Driver.seqRun_fall_frame (n := x)
      (fun i hi hdef => hxD (hok.defs i hi x hdef)) hseq
    change VHolds v (ρ' (gn x))
    rw [← hag x (.inr (hno x hsx)), he]
    exact hv x v hx
  · rcases hres with hr | ⟨hlen, hvals⟩
    · exact Or.inl hr
    · refine Or.inr ⟨hlen, fun j rs v h1 h2 => ?_⟩
      obtain ⟨d, cls, hrs, hh, hv⟩ := hvals j rs v h1 h2
      refine ⟨d, cls, hrs, hh, ?_⟩
      change VHolds v (ρ' (gn d))
      rw [← hag d (hclass d hh)]
      exact hv

/-- Publish statement results through the driver's post-statement alias map. -/
theorem nativeResultFrame_held {fr fr' : Clif.Frame} {ρ : Nat → CV} {gn gn' : Nat → Nat}
    {st : LState} {results : List Nat} {rss : List (List Reg)} {vals : List Clif.Val}
    (hold : ValsHeld fr (ρ ∘ gn)) (hres : results = [] ∨ ResultsHeld st.nextVreg fr rss vals (ρ ∘ gn))
    (hset : fr.regs.setMany results vals = some fr'.regs) (hnd : results.Nodup)
    (hkeep : ∀ d, d ∉ results → gn' d = gn d)
    (halias : ∀ (i d n : Nat) (c : RegClass),
      results[i]? = some d → rss[i]? = some [Reg.vreg n c] → gn' d = gn n) :
    ValsHeld fr' (ρ ∘ gn') := by
  intro d v hv
  by_cases hd : d ∈ results
  · obtain ⟨i, a, hi, ha, he⟩ := Driver.setMany_mem hset hnd d hd
    rw [hv] at he
    cases he
    rcases hres with hn | ⟨hlen, hh⟩
    · simp [hn] at hd
    have hlt : i < rss.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp ha).1
    have hr := List.getElem?_eq_getElem hlt
    obtain ⟨n, c, hr', _, hn⟩ := hh i _ _ hr ha
    change VHolds v (ρ (gn' d))
    rw [halias i d n c hi (hr.trans (congrArg some hr'))]
    exact hn
  · have he := Driver.setMany_other hset hd
    rw [hv] at he
    change VHolds v (ρ (gn' d))
    rw [hkeep d hd]
    exact hold d v he.symm

end E2E
