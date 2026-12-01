import FV.Backend.Proof.IselFloatMem

namespace Backend.Proof

/-- A vector load's full-width register value retains all bits of the CLIF payload. -/
theorem load_q_holds {ty : Clif.Ty} {n : Nat}
    {raw : BitVec n} {r : CV} (h : ∀ i, raw.getLsbD i = r.getLsbD i) :
    VHolds ⟨ty, raw.zeroExtend ty.width⟩ r := by
  simp only [VHolds, BitVec.zeroExtend_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_setWidth, h]

/-- An allocated Q register holding a CLIF vector supplies exactly the payload of a 16-byte store. -/
theorem store_q_payload {ty : Clif.Ty} (hw : ty.width = 128) {bits : BitVec ty.width} {r : CV}
    (h : VHolds ⟨ty, bits⟩ r) : bits.cast hw = r := by
  change r.setWidth ty.width = bits at h
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_setWidth]
  simp [hw, hi]

/-- A Q load from a disjoint, initialized 16-byte region reads the complete register value. -/
def QLoadRefines (Rd F : BitVec 64 → Prop) (sb : Nat) (isem : Sem) : Prop :=
  ∀ (d : Nat) (am : AMode) (fl : Clif.MemFlags) (uses : List CV)
    (w : Arm.ArmState) (a : BitVec 64),
    amodeAddr sb am 16 uses w = some a → Avoids F 16 a →
    (∀ k < 16, Rd (a + BitVec.ofNat 64 k)) →
    ∃ w', isem (.load .fpuLoad128 (.vreg d .float) am fl) uses w =
        some ([Arm.read_mem_bytes 16 a w], w', .next) ∧ SameWorld F w' w

private theorem qload_ops (d : Nat) {am : AMode} (h : AmVregs am) (fl : Clif.MemFlags) :
    DefAmOps (.load .fpuLoad128 (.vreg d .float) am fl) d am := by
  rcases am_operands_cases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, e, rfl⟩ | ⟨a, b, e, rfl⟩ |
    ⟨a, i, rfl⟩ | ⟨a, i, rfl⟩ | ⟨a, i, rfl⟩ | hnil
  all_goals first
    | exact ⟨⟨_, rfl, fun ρ => rfl, rfl, fun ρ x => rfl⟩, rfl, rfl⟩
    | (cases am <;> simp [AMode.regs] at hnil <;>
        exact ⟨⟨_, rfl, fun ρ => rfl, rfl, fun ρ x => rfl⟩, rfl, rfl⟩)

/-- A native full-width load refines the source load under the checked address and world
contracts. The existing lowering interface does not assert memory-trap refinement. -/
theorem qload_lower_ok {Rd F : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function} {ctx : Ctx}
    (hMR : MRStable F MR) (hQ : QLoadRefines Rd F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR) {st st2 : LState} {ms : List MInst}
    {am : AMode} {ty : Clif.Ty} {fl : Clif.MemFlags} {p : Nat} {off : Int} {results : List Nat}
    (hok : AmOk F isem sb ctx st st2 ms am 16 p off) (hbt : ty.bytes = 16)
    (hfl : fl.endianness ≠ some .big) (hp64 : ctx.valueType? p = some (.int 64)) :
    LowerInstOkR Rd isem MR env cp ctx (.load .load ty fl p off) results st [[(st2.fresh .float).1]]
      ((st2.fresh .float).2.emit (.load .fpuLoad128 (st2.fresh .float).1 am fl))
      (ms ++ [.load .fpuLoad128 (st2.fresh .float).1 am fl]) := by
  rw [fresh_fst_f]
  have hops := qload_ops st2.nextVreg hok.vregs fl
  have hfr := hok.frag.append (frag_one_f st2 _ hops.defs)
  refine ⟨hfr.mono, hfr.defs, ?_⟩
  intro fr cm ρ w hf hv hdfg hmr hRd
  rw [instOutcome_load]
  cases he : Clif.evalInst fr cm (.load .load ty fl p off) with
  | trap c => intro h; simp [explicitTrapInst] at h
  | stuck _ => trivial
  | ok r =>
    obtain ⟨vals, cm'⟩ := r
    obtain ⟨pv, raw, hpv, hle, hvalid, hread, rfl, rfl⟩ := evalInst_load_inv hfl he
    dsimp only
    have hrt := rtOk_ofT hctx hMRo hf hv hdfg hmr
    obtain ⟨hU, hAv, ρ1, w1, hr1, hw1, haddr⟩ := hok.run fr ρ w pv hrt hpv (pv_i64 hdfg hp64 hpv)
    have hmr1 := hMR _ _ _ _ hw1 hmr
    rw [effAddr_ofInt] at haddr
    generalize Clif.effAddr pv off = A at haddr hvalid hread
    have hsz : Clif.LoadOp.size ty .load = 16 := hbt
    obtain ⟨hA64, hF⟩ := hMRo.valid _ _ _ _ _ hmr1 hvalid
    have havoid : Avoids F 16 (BitVec.ofNat 64 A) := by
      intro k hk
      rw [← BitVec.ofNat_add]
      exact hF k (by omega)
    have hrd : ∀ k < 16, Rd (BitVec.ofNat 64 A + BitVec.ofNat 64 k) := by
      intro k hk
      rw [← BitVec.ofNat_add]
      have hk' : k < Clif.LoadOp.size ty .load := by omega
      exact hRd _ (valid_sub hvalid hk') ((readBits_spec hread).1 k hk')
    obtain ⟨w2, hs, hsw⟩ := hQ st2.nextVreg am fl _ w1 _ haddr havoid hrd
    obtain ⟨ops, hopsE, hvu, hlen, hupd⟩ := hops.ops
    rw [← hvu] at hs
    have hr2 := seqRun_isem_one hopsE hs (by rw [hlen]; rfl)
    refine ⟨?_, _, w2, seqRun_append_fall' isem hr1 hr2, .inr ⟨rfl, ?_⟩,
      hMR _ _ _ _ hsw.toNF hmr1⟩
    · refine UsesLo.append hU fun m hm u hu => ?_
      simp only [List.mem_singleton] at hm; subst hm
      rw [hops.uses] at hu
      exact hAv u hu
    · intro j rs v hrs hv'
      cases j with
      | succ j => simp at hrs
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hrs hv'
        subst hrs hv'
        refine ⟨st2.nextVreg, .float, rfl, .inl hok.frag.mono, ?_⟩
        rw [hupd, upd_same]
        have hbits := readBits_getLsbD_eq (s := w1) hread (by omega)
          (fun i hi b hb => hMRo.bytes _ _ _ _ b hmr1 (valid_sub hvalid hi) hb)
        simp only [Clif.LoadOp.signed, Bool.false_eq_true, ↓reduceIte]
        apply load_q_holds
        intro i
        exact (hbits i).trans (congrArg
          (fun n => (Arm.read_mem_bytes n (BitVec.ofNat 64 A) w1).getLsbD i) hsz)

/-- A Q store writes one complete register to a disjoint 16-byte region. -/
def QStoreRefines (F : BitVec 64 → Prop) (sb : Nat) (isem : Sem) : Prop :=
  ∀ (d : Nat) (am : AMode) (fl : Clif.MemFlags) (v : CV) (uses : List CV)
    (w : Arm.ArmState) (a : BitVec 64),
    amodeAddr sb am 16 uses w = some a → Avoids F 16 a →
    ∃ w', isem (.store .fpuStore128 (.vreg d .float) am fl) (v :: uses) w =
        some ([], w', .next) ∧ SameWorld F w' (Arm.write_mem_bytes 16 a v w)

private theorem qstore_ops (v : Nat) {am : AMode} (h : AmVregs am) (fl : Clif.MemFlags) :
    StoreAmOps (.store .fpuStore128 (.vreg v .float) am fl) v am := by
  rcases am_operands_cases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, e, rfl⟩ | ⟨a, b, e, rfl⟩ |
    ⟨a, i, rfl⟩ | ⟨a, i, rfl⟩ | ⟨a, i, rfl⟩ | hnil
  all_goals first
    | exact ⟨⟨_, rfl, fun ρ => rfl, rfl, fun ρ => rfl⟩, rfl, rfl⟩
    | (cases am <;> simp [AMode.regs] at hnil <;>
        exact ⟨⟨_, rfl, fun ρ => rfl, rfl, fun ρ => rfl⟩, rfl, rfl⟩)

/-- The native Q store preserves the original 16-byte CLIF write on the joined memory world. -/
theorem qstore_lower_ok {F : BitVec 64 → Prop} {sb : Nat} {syms : String → Option Nat}
    {isem : Sem} {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function} {ctx : Ctx}
    (hMR : MRStable F MR) (hQ : QStoreRefines F sb isem)
    (hctx : CtxInvT f ctx true) (hMRo : MemRelOk F sb syms f MR) {st st2 : LState} {ms : List MInst}
    {am : AMode} {ty : Clif.Ty} {fl : Clif.MemFlags} {x p : Nat} {off : Int} {results : List Nat}
    (hok : AmOk F isem sb ctx st st2 ms am 16 p off) (hbytes : ty.bytes = 16)
    (hfl : fl.endianness ≠ some .big) (hp64 : ctx.valueType? p = some (.int 64))
    (hx : x < st.nextVreg) :
    LowerInstOk isem MR env cp ctx (.store .store ty fl x p off) results st []
      (st2.emit (.store .fpuStore128 (.vreg x .float) am fl))
      (ms ++ [.store .fpuStore128 (.vreg x .float) am fl]) := by
  have hops := qstore_ops x hok.vregs fl
  have hfr := hok.frag.append (frag_emit0 st2 _ hops.defs)
  refine ⟨hfr.mono, hfr.defs, ?_⟩
  intro fr cm ρ w hf hv hdfg hmr
  rw [instOutcome_store]
  cases he : Clif.evalInst fr cm (.store .store ty fl x p off) with
  | trap c => intro h; simp [explicitTrapInst] at h
  | stuck _ => trivial
  | ok r =>
    obtain ⟨vals, cm'⟩ := r
    obtain ⟨a, pv, hax, hpv, hle, hvalid, rfl, rfl⟩ := evalInst_store_inv hfl he
    dsimp only
    have hbt : Clif.StoreOp.size ty .store = 16 := hbytes
    have hrt := rtOk_ofT hctx hMRo hf hv hdfg hmr
    obtain ⟨hU, hAv, ρ1, w1, hr1, hw1, haddr⟩ := hok.run fr ρ w pv hrt hpv (pv_i64 hdfg hp64 hpv)
    have hmr1 := hMR _ _ _ _ hw1 hmr
    rw [effAddr_ofInt] at haddr
    generalize Clif.effAddr pv off = A at haddr hvalid
    rw [hbt] at hvalid hle ⊢
    obtain ⟨hA64, hF⟩ := hMRo.valid _ _ _ _ _ hmr1 hvalid
    have havoid : Avoids F 16 (BitVec.ofNat 64 A) := by
      intro k hk
      rw [← BitVec.ofNat_add]
      exact hF k hk
    obtain ⟨w2, hs, hsw⟩ := hQ x am fl (ρ1 x) _ w1 _ haddr havoid
    obtain ⟨ops, hopsE, hvu, hlen, hupd⟩ := hops.ops
    rw [← hvu] at hs
    have hr2 := seqRun_isem_one hopsE hs (by rw [hlen]; rfl)
    have hxv := getAs_ok hax
    have hx1 : ρ1 x = ρ x := hok.frag.frame hr1 hx
    have hwidth : ty.width = 128 := by
      have hh : ty.bytes * 8 = ty.width := by cases ty <;> rfl
      omega
    refine ⟨?_, _, w2, seqRun_append_fall' isem hr1 hr2,
      .inr ⟨rfl, fun j rs v h => by simp at h⟩, ?_⟩
    · refine UsesLo.append hU fun m hm u hu => ?_
      simp only [List.mem_singleton] at hm; subst hm
      rw [hops.uses] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact .inr (by rw [hxv]; rfl)
      · exact hAv u hu
    · refine hMR _ _ _ _ hsw.toNF ?_
      have hval : a.setWidth 128 = ρ1 x := by
        rw [hx1, ← store_q_payload hwidth (hv x _ hxv)]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, hi, decide_true, Bool.true_and]
      rw [writeBits_setWidth A 16 a (by omega), hval]
      exact hMRo.store _ _ _ _ _ _ hmr1 hvalid

end Backend.Proof
