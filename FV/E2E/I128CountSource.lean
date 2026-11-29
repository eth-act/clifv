import FV.Backend.Lowering.StockI128
import FV.E2E.Statement

namespace E2E.I128Count

open Backend

inductive Kind where
  | leading | trailing
  deriving DecidableEq

def Kind.op : Kind → Clif.UnaryOp
  | .leading => .clz
  | .trailing => .ctz

def Kind.eval (k : Kind) (v : BitVec 128) : BitVec 128 :=
  Clif.Sem.unary k.op v

private theorem clz_above {w : Nat} {x : BitVec w} {i : Nat} (h : w - x.clz.toNat ≤ i) :
    x.getLsbD i = false := by
  have hv := BitVec.getLsbD_false_of_clzAuxRec (x := x) (n := w - 1)
    (by intro j hj; simp [show w ≤ j by omega]) (i - (w - x.clz.toNat))
  change x.getLsbD (w - x.clz.toNat + (i - (w - x.clz.toNat))) = false at hv
  simpa only [Nat.add_sub_of_le h] using hv

private theorem clz_highest {w : Nat} {x : BitVec w} {i : Nat} (hw : 0 < w)
    (one : x.getLsbD i = true) (above : ∀ j, i < j → x.getLsbD j = false) :
    x.clz.toNat = w - 1 - i := by
  have nz : x ≠ 0#w := by intro h; simp [h] at one
  have jone := BitVec.getLsbD_true_clz_of_ne_zero hw nz
  have hj : i ≤ w - 1 - x.clz.toNat := by
    apply Nat.le_of_not_gt
    intro hn
    have h := clz_above (x := x) (i := i) (by omega)
    rw [h] at one
    contradiction
  have hj' : w - 1 - x.clz.toNat ≤ i := by
    apply Nat.le_of_not_gt
    intro hn
    rw [above _ hn] at jone
    contradiction
  have lt : x.clz.toNat < w := by
    have h := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr nz)
    have hm := Nat.mod_le w (2 ^ w)
    exact Nat.lt_of_lt_of_le h hm
  omega

private theorem clz_join (hi lo : BitVec 64) : (hi ++ lo).clz.toNat =
    if hi = 0 then 64 + lo.clz.toNat else hi.clz.toNat := by
  by_cases hh : hi = 0
  · subst hi
    simp only [ite_true]
    by_cases hl : lo = 0
    · subst lo
      decide
    · let i := 63 - lo.clz.toNat
      have one : lo.getLsbD i = true := BitVec.getLsbD_true_clz_of_ne_zero (by decide) hl
      have lt : lo.clz.toNat < 64 := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr hl)
      have ilt : i < 64 := by dsimp only [i]; omega
      have one' : (0#64 ++ lo).getLsbD i = true := by rw [BitVec.getLsbD_append, ite_eq_left ilt, one]
      have ce := clz_highest (by decide) one' (fun j hj => by
        rw [BitVec.getLsbD_append]
        split
        · exact clz_above (by dsimp only [i] at hj; omega)
        · exact BitVec.getLsbD_zero)
      change ((0 : BitVec 64) ++ lo).clz.toNat = 128 - 1 - (63 - lo.clz.toNat) at ce
      omega
  · rw [ite_eq_right hh]
    let i := 63 - hi.clz.toNat
    have one : hi.getLsbD i = true := BitVec.getLsbD_true_clz_of_ne_zero (by decide) hh
    have lt : hi.clz.toNat < 64 := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr hh)
    have one' : (hi ++ lo).getLsbD (64 + i) = true := by
      rw [BitVec.getLsbD_append, ite_eq_right (by omega), Nat.add_comm, Nat.add_sub_cancel, one]
    have ce := clz_highest (by decide) one' (fun j hj => by
      rw [BitVec.getLsbD_append, ite_eq_right (by omega)]
      exact clz_above (by dsimp only [i] at hj; omega))
    simp only [i] at ce
    omega

/-- The `clz`/`lsr #6`/`madd` sequence returns the 128-bit leading-zero count, including
zero and inputs whose count crosses the word boundary. -/
theorem leading_pair (hi lo : BitVec 64) :
    0#64 ++ (lo.clz * (hi.clz >>> (6 : Nat)) + hi.clz) = (hi ++ lo).clz := by
  apply BitVec.eq_of_toNat_eq
  rw [clz_join]
  simp only [BitVec.toNat_append, BitVec.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or]
  by_cases hh : hi = 0
  · subst hi
    have h : (0 : BitVec 64).clz = 64#64 := BitVec.clz_eq_iff_eq_zero.mpr rfl
    simp only [h, ite_true]
    change (lo.clz * 1#64 + 64#64).toNat = 64 + lo.clz.toNat
    have hl : lo.clz.toNat ≤ 64 := BitVec.le_def.mp BitVec.clz_le
    simp only [BitVec.mul_one, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [ite_eq_right hh]
    have hc : hi.clz.toNat < 64 := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr hh)
    have hzero : hi.clz >>> (6 : Nat) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hc]
      rfl
    simp [hzero]

theorem trailing_pair (hi lo : BitVec 64) :
    0#64 ++ (hi.reverse.clz * (lo.reverse.clz >>> (6 : Nat)) + lo.reverse.clz) = (hi ++ lo).ctz := by
  rw [BitVec.ctz_eq_reverse_clz, BitVec.reverse_append, BitVec.cast_eq]
  exact leading_pair _ _

structure Source (f : Clif.Function) where
  kind : Kind
  block : Clif.Block
  src : Nat
  dest : Nat
  blocks : f.blocks = [block]
  params : block.params = [(src, .i128)]
  body : block.body = [⟨[dest], .unary kind.op .i128 src⟩]
  ret : block.term = .ret [dest]
  slots : f.slots = []
  signature : f.sig.params = [{ ty := .i128 }] ∧ f.sig.returns = [{ ty := .i128 }]

private def classify : Clif.UnaryOp → Option Kind
  | .clz => some .leading
  | .ctz => some .trailing
  | _ => none

/-- Recognize a unary count on an i128 ABI argument, independent of names, register
allocation, block numbering, and SSA IDs. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(src, .i128)] := b.params | none
  let [⟨[dest], .unary op .i128 _⟩] := b.body | none
  let kind ← classify op
  if h : f.blocks = [b] ∧ b.params = [(src, .i128)] ∧
      b.body = [⟨[dest], .unary kind.op .i128 src⟩] ∧ b.term = .ret [dest] ∧ f.slots = [] ∧
      f.sig.params = [{ ty := .i128 }] ∧ f.sig.returns = [{ ty := .i128 }] then
    let ⟨hb, hp, hi, ht, hs, ha, hr⟩ := h
    some ⟨kind, b, src, dest, hb, hp, hi, ht, hs, ha, hr⟩
  else none

theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok ([[ (.reg (.x 0), 8), (.reg (.x 1), 8)]], 0) ∧
    Stock.retLocs128 f.sig = .ok [[.x 0, .x 1]] := by
  constructor
  · unfold Stock.sigArgLocs128
    rw [a.signature.1]
    rfl
  · unfold Stock.retLocs128
    rw [a.signature.2]
    rfl

def argument (s : Arm.ArmState) : Clif.Val := ⟨.i128, xreg 1 s ++ xreg 0 s⟩

def result (k : Kind) (s : Arm.ArmState) : Clif.Val := ⟨.i128, k.eval (argument s).bits⟩

theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f [argument s] cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 2) cs = .returned [result a.kind s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = Clif.Regs.empty.set a.src (argument s) :=
    (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128] := by
    rw [entered.func, a.signature.2]; rfl
  let next : Clif.State := { cs with frame := { cs.frame with
    regs := cs.frame.regs.set a.dest (result a.kind s), body := [] } }
  have first : Clif.step env p cs = .next next := by
    simp [Clif.step, hbody, a.body, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, regs,
      Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure, argument, Clif.continueWith,
      Clif.Regs.setMany, next, result, Kind.eval] <;> rfl
  have second : Clif.step env p next = .done [result a.kind s] cs.mem.leave := by
    simp [next, Clif.step, hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
      Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
      result, hs, entered.callers, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  rw [show fuel + 2 = (fuel + 1) + 1 from rfl, Clif.runLoop_succ, first]
  exact (Clif.runLoop_succ env p fuel next).trans (by rw [second])

end E2E.I128Count
