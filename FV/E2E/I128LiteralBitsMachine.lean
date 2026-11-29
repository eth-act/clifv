import FV.E2E.I128Cmp
import FV.E2E.I128LogicMachine
import FV.Backend.Proof.RegallocMem

namespace E2E.I128LiteralBits

open Backend Backend.Proof

private abbrev R := Fin 18
private abbrev Words := Std.HashMap Nat (BitVec 64)

private inductive Op where
  | wide (neg : Bool) (d : R) (imm : Fin 65536) (hw : Fin 4)
  | keep (d : R) (imm : Fin 65536) (hw : Fin 4)
  | reverse (d n : R)

private def Op.dest : Op → R
  | .wide _ d _ _ | .keep d _ _ | .reverse d _ => d

private def Op.ins : Op → Insn
  | .wide neg d c h => .movWide (if neg then .movN else .movZ) true (.x d) ⟨c, h⟩
  | .keep d c h => .movk true (.x d) ⟨c, h⟩
  | .reverse d n => .bitRR .rbit true (.x d) (.x n)

private def bound (x n : Nat) : Option (Fin n) := if h : x < n then some ⟨x, h⟩ else none

private def candidate : Insn → Option Op
  | .movWide .movZ true (.x d) ⟨c, h⟩ => return .wide false (← bound d 18) (← bound c 65536) (← bound h 4)
  | .movWide .movN true (.x d) ⟨c, h⟩ => return .wide true (← bound d 18) (← bound c 65536) (← bound h 4)
  | .movk true (.x d) ⟨c, h⟩ => return .keep (← bound d 18) (← bound c 65536) (← bound h 4)
  | .bitRR .rbit true (.x d) (.x n) => return .reverse (← bound d 18) (← bound n 18)
  | _ => none

private def decode (line : Line) : Option { o : Op // line = .ins o.ins } := do
  let .ins i none := line | none
  let op ← candidate i
  if h : line = .ins op.ins then some ⟨op, h⟩ else none

private def Op.eval (r : Words) : Op → Option (BitVec 64)
  | o@(.wide ..) => some (LoadConstant.lcVal o.ins 0)
  | o@(.keep d ..) => LoadConstant.lcVal o.ins <$> r[d.val]?
  | .reverse _ n => BitVec.reverse <$> r[n.val]?

private def evaluate (words : Words) : List Line → Option Words
  | [] => some words
  | line :: rest => do
    let o ← decode line
    let v ← o.val.eval words
    evaluate (words.insert o.val.dest.val v) rest

private def cmpCode (negative : Bool) : Clif.IntCC := if negative then .ne else .eq

private def result (negative : Bool) (rs : I128Cmp.Registers) (r : Words) : Option (BitVec 8) := do
  let xl ← r[rs.xl.val]?
  let xh ← r[rs.xh.val]?
  let yl ← r[rs.yl.val]?
  let yh ← r[rs.yh.val]?
  return Clif.Sem.icmp (cmpCode negative) (xh ++ xl) (yh ++ yl)

structure Machine (fa : FnAsm) where
  label : Lbl
  prep : List Line
  rs : I128Cmp.Registers
  negative : Bool
  expected : BitVec 8
  bin : FnBin
  lines : fa.lines.toList = .label label :: ((prep ++ I128Cmp.body (cmpCode negative) rs) ++ [.ins .ret])
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = []
  evaluates : (evaluate {} prep >>= result negative rs) = some expected

def Machine.body {fa : FnAsm} (a : Machine fa) : List Line := a.prep ++ I128Cmp.body (cmpCode a.negative) a.rs

def checkMachine (fa : FnAsm) : Option (Machine fa) := do
  let .label lbl :: code := fa.lines.toList | none
  let .ins .ret none :: .ins (.cset (.x 0) c) none :: .ins (.ccmp true (.x xh) (.x yh) _ _) none ::
      .ins (.aluRRR .subS true .xzr (.x xl) (.x yl)) none :: rev := code.reverse | none
  let negative ← match c with | .eq => some false | .ne => some true | _ => none
  let rs : I128Cmp.Registers := ⟨← bound xl 19, ← bound xh 19, ← bound yl 19, ← bound yh 19⟩
  let prep := rev.reverse
  if h : fa.lines.toList = .label lbl :: ((prep ++ I128Cmp.body (cmpCode negative) rs) ++ [.ins .ret]) then
    match he : evaluate {} prep >>= result negative rs, hb : fa.layout with
    | some v, .ok b =>
      if hn : b.relocs = [] ∧ b.traps = [] then some ⟨lbl, prep, rs, negative, v, b, h, hb, hn.1, hn.2, he⟩
      else none
    | _, _ => none
  else none

private def Agrees (r : Words) (s : Arm.ArmState) : Prop :=
  ∀ n v, r[n]? = some v → n < 18 ∧ xreg n s = v

private def write (d : R) (v : BitVec 64) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w .PC (Arm.r .PC s + 4#64) (Arm.w (.GPR (BitVec.ofNat 5 d.val)) v s)

private theorem keep (d : R) (v : BitVec 64) (s : Arm.ArmState) : I128Cmp.Keeps s (write d v s) := by
  refine ⟨by simp [write, Arm.ArmState.mem_w_eq_mem], ?_⟩
  intro f hp _ hf
  have hn : f ≠ .GPR (BitVec.ofNat 5 d.val) := fun e => hf ⟨⟨d.val, by have := d.isLt; omega⟩, e⟩
  simp [write, Arm.r_of_w_different hp, Arm.r_of_w_different hn]

private theorem update {r : Words} {s : Arm.ArmState} (h : Agrees r s) (d : R) (v : BitVec 64) :
    Agrees (r.insert d.val v) (write d v s) := by
  intro n a ha
  by_cases hd : n = d.val
  · subst n
    have hv : v = a := by simpa using ha
    exact ⟨d.isLt, by simp [xreg, write, Arm.r_of_w_different, Arm.r_of_w_same, hv]⟩
  · have he : r[n]? = some a := by simpa [Std.HashMap.getElem?_insert, Ne.symm hd] using ha
    obtain ⟨hn, hr⟩ := h n a he
    have hn' : BitVec.ofNat 5 n ≠ BitVec.ofNat 5 d.val := by
      intro eq
      have H := congrArg BitVec.toNat eq
      simp [Nat.mod_eq_of_lt (show n < 32 by omega), Nat.mod_eq_of_lt (show d.val < 32 by have := d.isLt; omega)] at H
      exact hd H
    exact ⟨hn, by simpa [xreg, write, Arm.r_of_w_different, hn'] using hr⟩

private theorem Op.exec {r : Words} {s : Arm.ArmState} (agree : Agrees r s) {op : Op} {v : BitVec 64}
    (h : op.eval r = some v) (env : Env) :
    ∃ a, op.ins.toArmInst env = .ok a ∧ Arm.exec_inst a s = write op.dest v s := by
  cases op with
  | wide neg d c i =>
    cases Option.some.inj h
    let w : MoveWideOp := if neg then .movN else .movZ
    have hw : w = .movZ ∨ w = .movN := by cases neg; exact .inl rfl; exact .inr rfl
    have hd : d.val ≤ 30 := by have := d.isLt; omega
    obtain ⟨a, he, hs⟩ := LoadConstant.exec_movWide hd c.isLt w hw true i.isLt env
    exact ⟨a, he, by cases neg <;> exact hs s⟩
  | keep d c i =>
    cases he : r[d.val]? with
    | none => simp [Op.eval, he] at h
    | some x =>
      have eq : v = LoadConstant.lcVal (Op.keep d c i).ins x := by simpa [Op.eval, he] using h.symm
      have hd : d.val ≤ 30 := by have := d.isLt; omega
      obtain ⟨a, hv, hs⟩ := LoadConstant.exec_movk' hd c.isLt true i.isLt env
      refine ⟨a, hv, ?_⟩
      have hr : Arm.r (.GPR (BitVec.ofNat 5 d.val)) s = x := (agree _ _ he).2
      rw [hs s, hr, eq]
      rfl
  | reverse d n =>
    cases he : r[n.val]? with
    | none => simp [Op.eval, he] at h
    | some x =>
      have eq : v = x.reverse := by simpa [Op.eval, he] using h.symm
      have hn : n.val ≤ 30 := by have := n.isLt; omega
      have enc : (Reg.x n).encZR = .ok (BitVec.ofNat 5 n.val) := by simp [Reg.encZR, hn, pure, Except.pure]
      obtain ⟨a, ha, hr⟩ := I128Logic.exec_rbit_word env d.isLt enc s
      have e : Arm.read_gpr_zr 64 (BitVec.ofNat 5 n.val) s = x := by
        have hN := ofNat5_ne31 hn
        have hx : Arm.r (.GPR (BitVec.ofNat 5 n.val)) s = x := (agree _ _ he).2
        simp [Arm.read_gpr_zr, Arm.read_gpr, hN, hx]
      exact ⟨a, ha, by rw [hr, e, eq]; rfl⟩

private theorem evaluate_steps (env : Env) (prep : List Line) {r q : Words} {s : Arm.ArmState}
    (ha : Agrees r s) (he : evaluate r prep = some q) :
    ∃ t, StepsOk env prep s t ∧ I128Cmp.Keeps s t ∧ Agrees q t := by
  induction prep generalizing env r s with
  | nil =>
    change some r = some q at he
    cases Option.some.inj he
    exact ⟨s, rfl, ⟨rfl, fun _ _ _ _ => rfl⟩, ha⟩
  | cons ln tl ih =>
    simp only [evaluate, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨o, rfl⟩, _, v, hv, ht⟩ := he
    obtain ⟨i, hi, hx⟩ := o.exec ha hv env
    have hstep : StepsOk env [.ins o.ins] s (write o.dest v s) :=
      I128Cmp.stepsOne hi hx (by simp [write, Arm.r_of_w_same]) (by simp [write, Arm.r_of_w_different])
    obtain ⟨t, ts, kt, hat⟩ := ih { env with pc := env.pc + 4 } (update ha o.dest v) ht
    exact ⟨t, StepsOk.append hstep ts, (keep _ _ _).trans kt, hat⟩

private theorem evaluate_lines (prep : List Line) (r q : Words) (he : evaluate r prep = some q) :
    ∀ ln ∈ prep, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  induction prep generalizing r with
  | nil => simp
  | cons ln tl ih =>
    simp only [evaluate, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨o, rfl⟩, _, v, hv, ht⟩ := he
    intro ln hl
    rcases List.mem_cons.mp hl with h | h
    · subst ln
      refine ⟨_, _, rfl, ?_⟩
      cases o <;> rfl
    · exact ih _ ht ln h

theorem Machine.bodyLines {fa : FnAsm} (m : Machine fa) :
    ∀ ln ∈ m.body, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  have he := m.evaluates
  simp only [bind, Option.bind_eq_some_iff] at he
  obtain ⟨q, hq, _⟩ := he
  intro ln hl
  rcases List.mem_append.mp hl with h | h
  · exact evaluate_lines _ _ _ hq _ h
  · exact I128Cmp.bodyLines _ _ _ h

theorem Machine.bodySteps {fa : FnAsm} (m : Machine fa) (env : Env) (s : Arm.ArmState) :
    ∃ t, StepsOk env m.body s t ∧ I128Cmp.Keeps s t ∧ (xreg 0 t).setWidth 8 = m.expected := by
  have he := m.evaluates
  simp only [bind, Option.bind_eq_some_iff, result, pure, Option.some.injEq] at he
  obtain ⟨q, hq, xl, hxl, xh, hxh, yl, hyl, yh, hyh, eq⟩ := he
  have empty : Agrees {} s := fun _ _ h => by simp at h
  obtain ⟨u, up, uk, h⟩ := evaluate_steps env m.prep empty hq
  obtain ⟨t, tp, tk, hr⟩ := I128Cmp.bodySteps { env with pc := env.pc + 4 * m.prep.length } u
    (cmpCode m.negative) m.rs
  refine ⟨t, StepsOk.append up tp, uk.trans tk, ?_⟩
  rw [hr, (h _ _ hxl).2, (h _ _ hxh).2, (h _ _ hyl).2, (h _ _ hyh).2, ← eq]
  rfl

end E2E.I128LiteralBits
