import FV.E2E.Statement

/-!
# Symbolic bits for the i128 bitwise leaf checker

At a fixed bit offset within each ABI word there are eight input bits, one per argument
register. A symbolic word consists of a complete truth table and the direction in which
it reads those input bits. This also describes RBIT without enumerating concrete words.
-/

namespace E2E.I128Logic

abbrev Table := BitVec 256

def pack {n : Nat} (bits : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast List.length_ofFn

theorem pack_bit {n : Nat} (bits : Fin n → Bool) (i : Nat) (hi : i < n) :
    (pack bits).getLsbD i = bits ⟨i, hi⟩ := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD,
    List.getElem?_ofFn, hi, dite_true, Option.getD_some]

private def projections : Vector Table 8 := Vector.ofFn fun v : Fin 8 =>
  pack fun i => (BitVec.ofNat 8 i).getLsbD v

structure Word where
  bits : Table
  reversed : Bool := false
  deriving DecidableEq

def input (v : Fin 8) : Word := ⟨projections[v.val], false⟩

def Word.compl (w : Word) : Word := { w with bits := ~~~w.bits }

def Word.reverse (w : Word) : Word := { w with reversed := !w.reversed }

private def Word.offset (w : Word) (i : Nat) : Nat := if w.reversed then 63 - i else i

private def assignment (s : Arm.ArmState) (i : Nat) : BitVec 8 :=
  pack fun v => (xreg v s).getLsbD i

/-- A symbolic word describes all 64 bits of this word on this ABI entry state. -/
def Holds (s : Arm.ArmState) (t : Word) (v : BitVec 64) : Prop :=
  ∀ i < 64, t.bits.getLsbD (assignment s (t.offset i)).toNat = v.getLsbD i

theorem Holds.unique {s : Arm.ArmState} {t : Word} {a b : BitVec 64}
    (ha : Holds s t a) (hb : Holds s t b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => (ha i hi).symm.trans (hb i hi)

theorem input_holds (s : Arm.ArmState) (v : Fin 8) : Holds s (input v) (xreg v s) := by
  intro i hi
  simp only [input, Word.offset, Bool.false_eq_true, ite_false, projections, Vector.getElem_ofFn]
  rw [pack_bit _ _ (assignment s i).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    assignment, pack_bit _ _ v.isLt]

theorem Holds.zero (s : Arm.ArmState) (d : Bool) : Holds s ⟨0, d⟩ 0 := by
  intro i hi
  simp

theorem Holds.compl {s : Arm.ArmState} {t : Word} {v : BitVec 64} (h : Holds s t v) :
    Holds s t.compl (~~~v) := by
  intro i hi
  change (~~~t.bits).getLsbD (assignment s (t.offset i)).toNat = _
  simp only [BitVec.getLsbD_not, (assignment s _).isLt, hi, decide_true, Bool.true_and, h i hi]

theorem Holds.reverse {s : Arm.ArmState} {t : Word} {v : BitVec 64} (h : Holds s t v) :
    Holds s t.reverse v.reverse := by
  intro i hi
  have he := h (63 - i) (by omega)
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  have hidx : t.reverse.offset i = t.offset (63 - i) := by
    cases t with
    | mk bits reversed =>
      cases reversed <;> simp [Word.reverse, Word.offset]
      omega
  change t.bits.getLsbD (assignment s (t.reverse.offset i)).toNat =
    (decide (i < 64) && v.getLsbD (63 - i))
  simpa only [hidx, hi, decide_true, Bool.true_and] using he

inductive Bin where
  | and | or | xor
  deriving DecidableEq

def Bin.eval (op : Bin) (a b : BitVec n) : BitVec n :=
  match op with
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

/-- Two tables may combine when they read the same input bit position. Zero can be moved
to the other direction, notably for the architectural zero register in `orn`. -/
def Word.bin (op : Bin) (a b : Word) : Option Word :=
  if a.reversed = b.reversed ∨ b.bits = 0 then some ⟨op.eval a.bits b.bits, a.reversed⟩
  else if a.bits = 0 then some ⟨op.eval a.bits b.bits, b.reversed⟩
  else none

private theorem holds_bin_at {s : Arm.ArmState} {ta tb : Table} {a b : BitVec 64} {d : Bool}
    (ha : Holds s ⟨ta, d⟩ a) (hb : Holds s ⟨tb, d⟩ b) (op : Bin) :
    Holds s ⟨op.eval ta tb, d⟩ (op.eval a b) := by
  intro i hi
  specialize ha i hi
  specialize hb i hi
  cases op <;> simp only [Word.offset, Bin.eval, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_xor] at ha hb ⊢ <;> rw [ha, hb]

theorem Holds.bin {s : Arm.ArmState} {ta tb r : Word} {a b : BitVec 64}
    (ha : Holds s ta a) (hb : Holds s tb b) {op : Bin} (h : Word.bin op ta tb = some r) :
    Holds s r (op.eval a b) := by
  unfold Word.bin at h
  split at h
  · rename_i hsame
    cases h
    rcases hsame with he | he
    · exact holds_bin_at ha (he ▸ hb) op
    · have bz : b = 0 := hb.unique (by cases tb; cases he; exact Holds.zero _ _)
      subst b
      exact holds_bin_at ha (he ▸ Holds.zero _ _) op
  · split at h
    · rename_i hz
      cases h
      have az : a = 0 := ha.unique (by cases ta; cases hz; exact Holds.zero _ _)
      subst a
      exact holds_bin_at (hz ▸ Holds.zero _ _) hb op
    · cases h

structure Pair where
  lo : Word
  hi : Word
  deriving DecidableEq

def Pair.compl (a : Pair) : Pair := ⟨a.lo.compl, a.hi.compl⟩

def Pair.reverse (a : Pair) : Pair := ⟨a.hi.reverse, a.lo.reverse⟩

def Pair.bin (op : Bin) (a b : Pair) : Option Pair := do
  pure ⟨← Word.bin op a.lo b.lo, ← Word.bin op a.hi b.hi⟩

def Pair.select (mask x y : Pair) : Option Pair := do
  let on ← mask.bin .and x
  let off ← mask.compl.bin .and y
  on.bin .or off

def Pair.Holds (s : Arm.ArmState) (a : Pair) (b : BitVec 128) : Prop :=
  ∃ lo hi : BitVec 64, b = hi ++ lo ∧ I128Logic.Holds s a.lo lo ∧ I128Logic.Holds s a.hi hi

theorem Pair.holds_append {s : Arm.ArmState} {p : Pair} {lo hi : BitVec 64}
    (hl : I128Logic.Holds s p.lo lo) (hh : I128Logic.Holds s p.hi hi) : p.Holds s (hi ++ lo) :=
  ⟨lo, hi, rfl, hl, hh⟩

theorem Pair.Holds.compl {s : Arm.ArmState} {p : Pair} {b : BitVec 128} (h : p.Holds s b) :
    p.compl.Holds s (~~~b) := by
  obtain ⟨lo, hi, rfl, hl, hh⟩ := h
  rw [BitVec.not_append]
  exact holds_append hl.compl hh.compl

theorem Pair.Holds.reverse {s : Arm.ArmState} {p : Pair} {b : BitVec 128} (h : p.Holds s b) :
    p.reverse.Holds s b.reverse := by
  obtain ⟨lo, hi, rfl, hl, hh⟩ := h
  rw [BitVec.reverse_append, BitVec.cast_eq]
  exact holds_append hh.reverse hl.reverse

theorem Pair.Holds.bin {s : Arm.ArmState} {p q r : Pair} {a b : BitVec 128}
    (ha : p.Holds s a) (hb : q.Holds s b) {op : Bin} (he : Pair.bin op p q = some r) :
    r.Holds s (op.eval a b) := by
  obtain ⟨lo, hi, rfl, hl, hh⟩ := ha
  obtain ⟨lo', hi', rfl, hl', hh'⟩ := hb
  simp only [Pair.bin, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
  obtain ⟨_, he₀, _, he₁, rfl⟩ := he
  have low := hl.bin hl' he₀
  have high := hh.bin hh' he₁
  cases op
  · rw [show Bin.eval .and _ _ = _ &&& _ from rfl, BitVec.and_append]
    exact holds_append low high
  · rw [show Bin.eval .or _ _ = _ ||| _ from rfl, BitVec.or_append]
    exact holds_append low high
  · rw [show Bin.eval .xor _ _ = _ ^^^ _ from rfl, BitVec.xor_append]
    exact holds_append low high

theorem Pair.Holds.select {s : Arm.ArmState} {pm px py out : Pair} {m x y : BitVec 128}
    (hm : pm.Holds s m) (hx : px.Holds s x) (hy : py.Holds s y) (he : pm.select px py = some out) :
    out.Holds s (Clif.Sem.bitselect m x y) := by
  simp only [Pair.select, bind, Option.bind_eq_some_iff] at he
  obtain ⟨a, ha, b, hb, hout⟩ := he
  exact (hm.bin hx ha).bin (hm.compl.bin hy hb) hout

theorem Pair.Holds.unique {s : Arm.ArmState} {p : Pair} {a b : BitVec 128}
    (ha : p.Holds s a) (hb : p.Holds s b) : a = b := by
  obtain ⟨lo, hi, rfl, hl, hh⟩ := ha
  obtain ⟨lo', hi', rfl, hl', hh'⟩ := hb
  rw [hl.unique hl', hh.unique hh']

end E2E.I128Logic
