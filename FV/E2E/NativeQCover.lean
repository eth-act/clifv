import FV.E2E.RegLevelCorrect
import FV.E2E.NativeQMemMachine

namespace Backend.Proof
def qMemAddrB : AMode → Bool
  | .slotOffset _ | .spOffset _ | .fpOffset _ => true
  | .unscaled (.vreg _ .int) off => decide (-256 ≤ off ∧ off < 256)
  | .unsignedOffset (.vreg _ .int) off => decide (off % 16 = 0 ∧ off / 16 < 4096)
  | .regReg (.vreg _ .int) (.vreg _ .int) | .regScaled (.vreg _ .int) (.vreg _ .int) => true
  | .regExtended (.vreg _ .int) (.vreg _ .int) e
  | .regScaledExtended (.vreg _ .int) (.vreg _ .int) e => decide (e = .uxtw ∨ e = .sxtw)
  | _ => false

theorem qMemAddrB_iff (am : AMode) : qMemAddrB am = true ↔ QMemAddr am := by
  constructor
  · intro h
    unfold qMemAddrB at h
    split at h
    all_goals try simp only [decide_eq_true_eq] at h
    all_goals first
      | exact .slot _
      | exact .sp _
      | exact .fp _
      | exact .unscaled _ _ h.1 h.2
      | exact .unsigned _ _ h.1 h.2
      | exact .reg _ _
      | exact .scaled _ _
      | exact .extended _ _ _ h
      | exact .scaledExtended _ _ _ h
      | cases h
  · intro h
    cases h <;> simp_all [qMemAddrB]


/-- Q-memory forms covered by the native operand and address proofs. -/
def IsQMemForm (i : MInst) : Prop :=
  ∃ d am fl, QMemAddr am ∧
    (i = .load .fpuLoad128 (.vreg d .float) am fl ∨
      i = .store .fpuStore128 (.vreg d .float) am fl)

def isQMemFormB : MInst → Bool
  | .load .fpuLoad128 (.vreg _ .float) am _
  | .store .fpuStore128 (.vreg _ .float) am _ => qMemAddrB am
  | _ => false

theorem isQMemFormB_iff (i : MInst) : isQMemFormB i = true ↔ IsQMemForm i := by
  constructor
  · intro h
    unfold isQMemFormB at h
    split at h
    · exact ⟨_, _, _, (qMemAddrB_iff _).1 h, .inl rfl⟩
    · exact ⟨_, _, _, (qMemAddrB_iff _).1 h, .inr rfl⟩
    · cases h
  · rintro ⟨_, am, _, hm, rfl | rfl⟩ <;> exact (qMemAddrB_iff am).2 hm

/-- Scalar coverage plus the native select and guarded Q-memory forms. -/
def FormsCoveredNativeQ (ctx : FnCtx) (vc : VCode) : Prop :=
  ∀ (b : Nat) (vb : VBlock) (k : Nat) (i : MInst),
    vc.blocks[b]? = some vb → vb.insts[k]? = some i →
    i.isCtl = true ∨ FormOk ctx i = true ∨ i.isPoolLoad = true ∨ IsQSelectForm i ∨ IsQMemForm i

def formsCoveredNativeQB (ctx : FnCtx) (vc : VCode) : Bool :=
  vc.blocks.all fun vb => vb.insts.all fun i =>
    i.isCtl || FormOk ctx i || i.isPoolLoad || isQSelectFormB i || isQMemFormB i

theorem formsCoveredNativeQB_iff (ctx : FnCtx) (vc : VCode) :
    formsCoveredNativeQB ctx vc = true ↔ FormsCoveredNativeQ ctx vc := by
  unfold formsCoveredNativeQB FormsCoveredNativeQ
  rw [array_all_iff]
  constructor
  · intro h b vb k i hb hi
    simpa [Bool.or_eq_true, or_assoc, isQSelectFormB_iff, isQMemFormB_iff] using
      (array_all_iff _ _).1 (h b vb hb) k i hi
  · intro h b vb hb
    rw [array_all_iff]
    intro k i hi
    simpa [Bool.or_eq_true, or_assoc, isQSelectFormB_iff, isQMemFormB_iff] using h b vb k i hb hi

/-- The exact-endpoint route cannot substitute clobbered locations or
havocked outputs. Check this at every instruction after preparation. -/
def nativeExactOpsB (vc : VCode) : Bool :=
  vc.blocks.all fun vb => vb.insts.all fun i =>
    i.keptDefs.isNone && i.normalDead.isNone && i.clobbers.isEmpty

theorem nativeExactOpsB_sound {vc : VCode} (h : nativeExactOpsB vc = true)
    {b k : Nat} {vb : VBlock} {i : MInst}
    (hb : vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some i) :
    (∀ ctl, havocFrom i ctl = none) ∧ i.clobbers = [] := by
  have hor := (array_all_iff _ _).1 ((array_all_iff _ _).1 h b vb hb) k i hi
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hor
  obtain ⟨⟨hk, hn⟩, hc⟩ := hor
  exact ⟨fun ctl => by simp [havocFrom, hk, hn], hc⟩

end Backend.Proof
