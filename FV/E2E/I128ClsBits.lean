import FV.E2E.I128CountSource

namespace E2E.I128WideUnary

private def normalize (negative : Bool) {n : Nat} (x : BitVec n) : BitVec n :=
  if negative then ~~~x else x

private theorem norm_head {n : Nat} (hn : 0 < n) (x : BitVec n) : (normalize x.msb x).msb = false := by
  cases hx : x.msb <;> simp [normalize, BitVec.msb_not, hx, hn]

private theorem clz_at_least_one {n : Nat} (hn : 0 < n) {x : BitVec n} (hx : x.msb = false) :
    1 ≤ x.clz.toNat := by
  by_cases h : 1 ≤ x.clz.toNat
  · exact h
  exfalso
  have hz : x.clz.toNat = 0 := by omega
  by_cases e : x = 0#n
  · have he := BitVec.clz_eq_iff_eq_zero.mpr e
    have hn' := Nat.lt_pow_self (n := n) (a := 2) (by decide)
    simp [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn'] at hz
    omega
  · have he := BitVec.getLsbD_true_clz_of_ne_zero hn e
    rw [hz, Nat.sub_zero, ← BitVec.msb_eq_getLsbD_last, hx] at he
    contradiction

private theorem cls_toNat {n : Nat} (hn : 0 < n) (x : BitVec n) :
    (Clif.Sem.cls x).toNat = (normalize x.msb x).clz.toNat - 1 := by
  let a := normalize x.msb x
  have hl : 1 ≤ a.clz.toNat := clz_at_least_one hn (norm_head hn x)
  have h := BitVec.toNat_sub_of_le (x := a.clz) (y := BitVec.ofNat n 1) (by
    apply BitVec.le_def.mpr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.lt_pow_self (n := n) (a := 2) (by decide); omega)]
    exact hl)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.lt_pow_self (n := n) (a := 2) (by decide); omega)] at h
  cases hx : x.msb <;> simpa [a, normalize, Clif.Sem.cls, hx] using h

def scalarCls (x : BitVec 64) : BitVec 64 :=
  ((x.extractLsb' 1 63 ^^^ x.extractLsb' 0 63).clz).setWidth 64

private theorem adjacentBit (x : BitVec 64) (i : Nat) (hi : i < 63) :
    (x.extractLsb' 1 63 ^^^ x.extractLsb' 0 63).getLsbD i =
      ((normalize x.msb x).getLsbD (1 + i) != (normalize x.msb x).getLsbD i) := by
  cases x.msb <;> simp [normalize, hi, show 1 + i < 64 by omega, show i < 64 by omega, bne]
  generalize x[1 + i] = a
  generalize x[i] = b
  cases a <;> cases b <;> rfl

theorem scalarCls_eq (x : BitVec 64) : scalarCls x = Clif.Sem.cls x := by
  let a := normalize x.msb x
  let d := x.extractLsb' 1 63 ^^^ x.extractLsb' 0 63
  have hpos := clz_at_least_one (by decide) (norm_head (by decide) x)
  have hz : d.clz.toNat = a.clz.toNat - 1 := by
    by_cases e : a = 0#64
    · have ed : d = 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [show d.getLsbD i = _ from adjacentBit x i hi]
        change (a.getLsbD (1 + i) != a.getLsbD i) = (0#63).getLsbD i
        simp [e]
      rw [ed]
      simp [e, BitVec.toNat_ofNat]
    · have lt : a.clz.toNat < 64 := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr e)
      let i := 63 - a.clz.toNat
      have bound : i < 63 := by change 1 ≤ a.clz.toNat at hpos; dsimp [i]; omega
      have one : a.getLsbD i = true := BitVec.getLsbD_true_clz_of_ne_zero (by decide) e
      have above (j : Nat) (h : i < j) : a.getLsbD j = false := by
        apply I128Count.clz_above; dsimp [i] at h; omega
      have dbit : d.getLsbD i = true := by
        rw [show d.getLsbD i = _ from adjacentBit x i bound]
        change (a.getLsbD (1 + i) != a.getLsbD i) = true
        rw [above _ (by omega), one]; rfl
      have dtop : ∀ j, i < j → d.getLsbD j = false := by
        intro j hj
        by_cases hlt : j < 63
        · rw [show d.getLsbD j = _ from adjacentBit x j hlt]
          change (a.getLsbD (1 + j) != a.getLsbD j) = false
          rw [above _ (by omega), above _ hj]; rfl
        · exact BitVec.getLsbD_of_ge d j (by omega)
      have out := I128Count.clz_highest (by decide) dbit dtop
      change d.clz.toNat = 63 - 1 - i at out
      dsimp [i] at out
      omega
  apply BitVec.eq_of_toNat_eq
  rw [cls_toNat (by decide)]
  change (d.clz.setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := d.clz.isLt; omega)]
  exact hz

private theorem normal_append (hi lo : BitVec 64) :
    normalize (hi ++ lo).msb (hi ++ lo) = normalize hi.msb hi ++ normalize hi.msb lo := by
  have h : (hi ++ lo).msb = hi.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]; rfl
  rw [h]
  cases hi.msb
  · rfl
  · exact BitVec.not_append

private theorem cls_cross (hi lo : BitVec 64) :
    (Clif.Sem.cls (hi ++ lo)).toNat = (Clif.Sem.cls hi).toNat +
      (if Clif.Sem.cls hi = 63#64 ∧ hi.msb = lo.msb then (Clif.Sem.cls lo).toNat + 1 else 0) := by
  rw [cls_toNat (by decide), normal_append, I128Count.clz_join]
  let h := normalize hi.msb hi
  let l := normalize hi.msb lo
  have hnat : (Clif.Sem.cls hi).toNat = h.clz.toNat - 1 := cls_toNat (by decide) hi
  by_cases hz : h = 0#64
  · have zc : h.clz = 64#64 := BitVec.clz_eq_iff_eq_zero.mpr hz
    have hi63 : Clif.Sem.cls hi = 63#64 := BitVec.eq_of_toNat_eq (by rw [hnat, zc]; decide)
    by_cases same : hi.msb = lo.msb
    · change (if h = 0 then 64 + l.clz.toNat else h.clz.toNat) - 1 = _
      have hz' : h = (0 : BitVec 64) := hz
      rw [ite_eq_left hz']
      simp only [hi63, true_and, same, ite_true, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have loPos := clz_at_least_one (by decide) (norm_head (by decide) lo)
      have loNat := cls_toNat (by decide) lo
      have leq : l = normalize lo.msb lo := by simp [l, same]
      rw [leq]
      omega
    · have lh : l.msb = true := by
        cases hs : hi.msb <;> cases ls : lo.msb <;>
          simp [l, normalize, BitVec.msb_not, hs, ls] at same ⊢
      rw [BitVec.msb_eq_getLsbD_last] at lh
      have z := I128Count.clz_highest (by decide) lh (fun j hj => BitVec.getLsbD_of_ge l j (by omega))
      change (if h = 0 then 64 + l.clz.toNat else h.clz.toNat) - 1 = _
      simp [hz, z, hi63, same]
  · have lt : h.clz.toNat < 64 := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr hz)
    have ne : Clif.Sem.cls hi ≠ 63#64 := by
      intro eq
      have h63 := congrArg BitVec.toNat eq
      rw [hnat] at h63
      change h.clz.toNat - 1 = 63 at h63
      omega
    change (if h = 0 then 64 + l.clz.toNat else h.clz.toNat) - 1 = _
    simp [hz, ne, hnat]

def signMatch (hi lo : BitVec 64) : BitVec 64 := (hi ^^^ ~~~lo) >>> (63 : Nat)

theorem nativeCls_eq (hi lo : BitVec 64) :
    0#64 ++ ((if scalarCls hi = 63#64 then scalarCls lo * signMatch hi lo + signMatch hi lo else 0) +
      scalarCls hi) = Clif.Sem.cls (hi ++ lo) := by
  have sm : signMatch hi lo = if hi.msb = lo.msb then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [signMatch, BitVec.getLsbD_ushiftRight]
    by_cases e : i = 0
    · subst i
      rw [Nat.add_zero, BitVec.getLsbD_xor, BitVec.getLsbD_not]
      have hiBit : hi.getLsbD 63 = hi.msb := (BitVec.msb_eq_getLsbD_last hi).symm
      have loBit : lo.getLsbD 63 = lo.msb := (BitVec.msb_eq_getLsbD_last lo).symm
      rw [hiBit, loBit]
      cases hi.msb <;> cases lo.msb <;> decide
    · rw [BitVec.getLsbD_of_ge _ _ (show 64 ≤ 63 + i by omega)]
      split
      · simp only [BitVec.getLsbD_one, e, decide_false, Bool.and_false]
      · exact BitVec.getLsbD_zero.symm
  rw [sm, scalarCls_eq, scalarCls_eq]
  apply BitVec.eq_of_toNat_eq
  rw [cls_cross]
  have bound (x : BitVec 64) : (Clif.Sem.cls x).toNat ≤ 63 := by
    rw [cls_toNat (by decide)]
    have h : (normalize x.msb x).clz.toNat ≤ 64 := BitVec.le_def.mp BitVec.clz_le
    omega
  have blo := bound lo
  have bhi := bound hi
  rw [BitVec.toNat_append]
  by_cases e : Clif.Sem.cls hi = 63#64 <;> by_cases h : hi.msb = lo.msb <;> simp [e, h]
  omega

end E2E.I128WideUnary
