import FV.E2E.I128ArithExpr
import FV.Backend.Lowering.StockI128

namespace E2E.I128Arith

open Backend

inductive Profile where
  | nullary | onePair | twoPairs | oneWord | twoWords | fourWords
  deriving DecidableEq

private def first : Pair := ⟨.input 1, .input 0⟩
private def second : Pair := ⟨.input 3, .input 2⟩

def Profile.args : Profile → List Value
  | .nullary => []
  | .onePair => [.pair first]
  | .twoPairs => [.pair first, .pair second]
  | .oneWord => [.word (.input 0)]
  | .twoWords => [.word (.input 0), .word (.input 1)]
  | .fourWords => [.word (.input 0), .word (.input 1), .word (.input 2), .word (.input 3)]

def Profile.arguments (p : Profile) (s : Arm.ArmState) : List Clif.Val := p.args.map (Value.eval s)

private def Profile.classify : List Clif.Ty → Option Profile
  | [] => some .nullary
  | [.i128] => some .onePair
  | [.i128, .i128] => some .twoPairs
  | [.i64] => some .oneWord
  | [.i64, .i64] => some .twoWords
  | [.i64, .i64, .i64, .i64] => some .fourWords
  | _ => none

def Profile.argLocs : Profile → List (List (ArgLoc × Nat))
  | .nullary => []
  | .onePair => [[(.reg (.x 0), 8), (.reg (.x 1), 8)]]
  | .twoPairs => [[(.reg (.x 0), 8), (.reg (.x 1), 8)], [(.reg (.x 2), 8), (.reg (.x 3), 8)]]
  | .oneWord => [[(.reg (.x 0), 8)]]
  | .twoWords => [[(.reg (.x 0), 8)], [(.reg (.x 1), 8)]]
  | .fourWords => [[(.reg (.x 0), 8)], [(.reg (.x 1), 8)], [(.reg (.x 2), 8)], [(.reg (.x 3), 8)]]

private inductive Op where
  | constant (bits : BitVec 64)
  | concat (lo hi : Nat)
  | extend (signed : Bool) (x : Nat)
  | addSub (op : AddSub) (x y : Nat)
  | mul (x y : Nat)
  | unary (complement : Bool) (x : Nat)
  | abs (x : Nat)

private def Op.clif : Op → Clif.Inst
  | .constant bits => .iconst .i64 bits
  | .concat lo hi => .iconcat .i64 lo hi
  | .extend sg x => .extend (if sg then .sextend else .uextend) .i128 x
  | .addSub op x y => .binary op.clif .i128 x y
  | .mul x y => .binary .imul .i128 x y
  | .unary complement x => .unary (if complement then .bnot else .ineg) .i128 x
  | .abs x => .unary .iabs .i128 x

private def decode (st : Clif.Stmt) : Option { a : Nat × Op // st = ⟨[a.1], a.2.clif⟩ } :=
  match st with
  | ⟨[d], .iconst .i64 v⟩ => some ⟨(d, .constant v), rfl⟩
  | ⟨[d], .iconcat .i64 lo hi⟩ => some ⟨(d, .concat lo hi), rfl⟩
  | ⟨[d], .extend .uextend .i128 x⟩ => some ⟨(d, .extend false x), rfl⟩
  | ⟨[d], .extend .sextend .i128 x⟩ => some ⟨(d, .extend true x), rfl⟩
  | ⟨[d], .binary .iadd .i128 x y⟩ => some ⟨(d, .addSub .add x y), rfl⟩
  | ⟨[d], .binary .isub .i128 x y⟩ => some ⟨(d, .addSub .sub x y), rfl⟩
  | ⟨[d], .binary .imul .i128 x y⟩ => some ⟨(d, .mul x y), rfl⟩
  | ⟨[d], .unary .ineg .i128 x⟩ => some ⟨(d, .unary false x), rfl⟩
  | ⟨[d], .unary .bnot .i128 x⟩ => some ⟨(d, .unary true x), rfl⟩
  | ⟨[d], .unary .iabs .i128 x⟩ => some ⟨(d, .abs x), rfl⟩
  | _ => none

private abbrev Regs := Std.HashMap Nat Value

private def word? (r : Regs) (i : Nat) : Option Expr := do
  let .word w ← r[i]? | none
  return w

private def pair? (r : Regs) (i : Nat) : Option Pair := do
  let .pair p ← r[i]? | none
  return p

private def Op.eval (r : Regs) : Op → Option Value
  | .constant v => some (.word (.imm v))
  | .concat lo hi => do return .pair ⟨← word? r hi, ← word? r lo⟩
  | .extend sg x => do
    let w ← word? r x
    return .pair ⟨if sg then .sign w else .imm 0, w⟩
  | .addSub op x y => do return .pair (Pair.addSub op (← pair? r x) (← pair? r y))
  | .mul x y => do return .pair ((← pair? r x).mul (← pair? r y))
  | .unary complement x => do
    let p ← pair? r x
    return .pair (if complement then p.complement else p.neg)
  | .abs x => do return .pair (← pair? r x).abs

private def bindArgs (r : Regs) : List Nat → List Value → Option Regs
  | [], [] => some r
  | id :: ids, v :: vs => bindArgs (r.insert id v) ids vs
  | _, _ => none

private def symbolise (dest : Nat) (r : Regs) : List Clif.Stmt → Option Pair
  | [] => pair? r dest
  | st :: rest => do
    let op ← decode st
    let v ← op.val.2.eval r
    symbolise dest (r.insert op.val.1 v) rest

structure Source (f : Clif.Function) where
  block : Clif.Block
  profile : Profile
  dest : Nat
  result : Pair
  blocks : f.blocks = [block]
  slots : f.slots = []
  signature : f.sig.params = profile.args.map (fun v => {ty := v.ty}) ∧ f.sig.returns = [{ty := .i128}]
  term : block.term = .ret [dest]
  symbolic : (do
    let regs ← bindArgs {} (block.params.map (·.1)) profile.args
    symbolise dest regs block.body) = some result

/-- Evaluate the actual original typed CLIF block, rather than the instructions selected by
legalization or lowering. Prefixes can construct pairs from words, constants, and extensions. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let .ret [d] := b.term | none
  let p ← Profile.classify (f.sig.params.map (·.ty))
  if h : f.blocks = [b] ∧ f.slots = [] ∧ b.term = .ret [d] ∧
      f.sig.params = p.args.map (fun v => {ty := v.ty}) ∧ f.sig.returns = [{ty := .i128}] then
    let ⟨hb, hs, ht, ha, hr⟩ := h
    match he : (do
      let regs ← bindArgs {} (b.params.map (·.1)) p.args
      symbolise d regs b.body) with
    | some out => some ⟨b, p, d, out, hb, hs, ⟨ha, hr⟩, ht, he⟩
    | none => none
  else none

theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok (a.profile.argLocs, 0) ∧ Stock.retLocs128 f.sig = .ok [[.x 0, .x 1]] := by
  unfold Stock.sigArgLocs128 Stock.retLocs128 sigRets sigParamBytes sigArgLocs sigArgs
  rw [a.signature.1, a.signature.2]
  cases a.profile <;> constructor <;> first | rfl | cbv

private def Agrees (s : Arm.ArmState) (sym : Regs) (regs : Clif.Regs) : Prop :=
  ∀ x v, sym[x]? = some v → regs x = some (v.eval s)

private theorem agree_insert {s : Arm.ArmState} {r : Regs} {rr : Clif.Regs}
    (h : Agrees s r rr) (d : Nat) (v : Value) : Agrees s (r.insert d v) (rr.set d (v.eval s)) := by
  intro x t ht
  by_cases he : x = d
  · subst x
    simp at ht
    subst t
    exact Clif.Regs.set_same ..
  · have ht' : r[x]? = some t := by simpa [Std.HashMap.getElem?_insert, Ne.symm he] using ht
    simpa [Clif.Regs.set, he] using h x t ht'

private theorem seed {s : Arm.ArmState} (ids : List Nat) (params : List Value)
    {r sym : Regs} {rr real : Clif.Regs} (h : Agrees s r rr)
    (sy : bindArgs r ids params = some sym) (re : rr.setMany ids (params.map (Value.eval s)) = some real) :
    Agrees s sym real := by
  induction ids generalizing params r rr with
  | nil =>
    cases params <;> simp [bindArgs] at sy re
    rwa [← sy, ← re]
  | cons id ids ih =>
    cases params with
    | nil => simp [bindArgs] at sy
    | cons v params => exact ih params (agree_insert h id v) sy re

private theorem word_read {s : Arm.ArmState} {sym : Regs} {r : Clif.Regs} (a : Agrees s sym r)
    {id : Nat} {v : Expr} (h : word? sym id = some v) : r id = some ⟨.i64, v.eval s⟩ := by
  cases he : sym[id]? with
  | none => simp [word?, he] at h
  | some x =>
    cases x with
    | pair _ => simp [word?, he] at h
    | word w =>
      have eq : w = v := by simpa [word?, he] using h
      exact eq ▸ a id _ he

private theorem pair_read {s : Arm.ArmState} {sym : Regs} {r : Clif.Regs} (a : Agrees s sym r)
    {id : Nat} {v : Pair} (h : pair? sym id = some v) : r id = some ⟨.i128, v.eval s⟩ := by
  cases he : sym[id]? with
  | none => simp [pair?, he] at h
  | some x =>
    cases x with
    | word _ => simp [pair?, he] at h
    | pair p =>
      have eq : p = v := by simpa [pair?, he] using h
      exact eq ▸ a id _ he

private theorem evalOp {s : Arm.ArmState} {r : Regs} {fr : Clif.Frame} {mem : Clif.Mem}
    (h : Agrees s r fr.regs) {op : Op} {v : Value} (he : op.eval r = some v) :
    Clif.evalInst fr mem op.clif = .ok ([v.eval s], mem) := by
  cases op with
  | constant c =>
    cases Option.some.inj he
    rfl
  | concat lo hi =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨b, hb, a, ha, rfl⟩ := he
    simp [Op.clif, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, word_read h ha, word_read h hb,
      Value.eval, Pair.eval, Clif.Ty.double?, Clif.Sem.iconcat, Clif.Res.ofOption, Clif.Val.as?,
      bind, Clif.Res.bind, pure] <;> rfl
  | extend sg id =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨x, hx, rfl⟩ := he
    have hu := unsigned_pair (x.eval s)
    have hs := signed_pair (x.eval s)
    cases sg <;>
      simp [Op.clif, Clif.evalInst, Clif.Frame.get, word_read h hx, Clif.Res.ofOption, Clif.Res.check,
        Clif.Ty.width, Value.eval, Pair.eval, Expr.eval, Clif.Sem.uextend, Clif.Sem.sextend,
        bind, Clif.Res.bind, pure, hu, hs]
  | addSub op x y =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    have ev := Pair.addSub_eval op a b s
    cases op <;> simp [Op.clif, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, pair_read h ha,
      pair_read h hb, AddSub.clif, Clif.BinaryOp.isShift, Clif.Res.ofOption, Clif.Val.as?,
      Value.eval, ev, AddSub.math, Clif.Sem.binary, Clif.Sem.iadd, Clif.Sem.isub, bind, Clif.Res.bind, pure] <;> rfl
  | mul x y =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    simp [Op.clif, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, pair_read h ha, pair_read h hb,
      Clif.BinaryOp.isShift, Clif.Res.ofOption, Clif.Val.as?, Value.eval, Pair.mul_eval,
      Clif.Sem.binary, Clif.Sem.imul, bind, Clif.Res.bind, pure] <;> rfl
  | unary complement x =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨p, hx, rfl⟩ := he
    cases complement <;> simp [Op.clif, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, pair_read h hx,
      Clif.Res.ofOption, Clif.Val.as?, Value.eval, Pair.neg_eval, Pair.complement_eval,
      Clif.Sem.unary, Clif.Sem.ineg, Clif.Sem.bnot, bind, Clif.Res.bind, pure] <;> rfl
  | abs x =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨p, hx, rfl⟩ := he
    simp [Op.clif, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, pair_read h hx,
      Clif.Res.ofOption, Clif.Val.as?, Value.eval, Pair.abs_eval, Clif.Sem.unary, bind, Clif.Res.bind, pure] <;> rfl

private theorem sourceSteps {f : Clif.Function} (a : Source f) {s : Arm.ArmState}
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) (body : List Clif.Stmt) {cs : Clif.State}
    {r : Regs} (hb : cs.frame.body = body) (ht : cs.frame.term = a.block.term)
    (hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128]) (hc : cs.callers = [])
    (hl : cs.frame.slots = []) (ha : Agrees s r cs.frame.regs)
    (he : symbolise a.dest r body = some a.result) :
    Clif.runLoop env p (fuel + body.length + 1) cs = .returned [⟨.i128, a.result.eval s⟩] cs.mem.leave := by
  induction body generalizing cs r with
  | nil =>
    have hv := pair_read ha he
    rw [show fuel + [].length + 1 = fuel + 1 from rfl, Clif.runLoop_succ]
    simp [Clif.step, hb, ht, a.term, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
      hv, Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
      hl, hc, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  | cons st rest ih =>
    cases hd : decode st with
    | none => simp [symbolise, hd] at he
    | some decoded =>
      rcases decoded with ⟨⟨d, op⟩, hst⟩
      cases hv : op.eval r with
      | none => simp [symbolise, hd, hv] at he
      | some v =>
        have hx : symbolise a.dest (r.insert d v) rest = some a.result := by
          simpa [symbolise, hd, hv] using he
        have hEval := evalOp (mem := cs.mem) ha hv
        let next : Clif.State := { cs with frame := { cs.frame with
          regs := cs.frame.regs.set d (v.eval s), body := rest } }
        have hstep : Clif.step env p cs = .next next := by
          rw [Clif.step_inst env p cs st rest hb (by rw [hst]; cases op <;> simp [Op.clif])
            (by rw [hst]; cases op <;> simp [Op.clif]), hst, hEval]
          rfl
        rw [show fuel + (st :: rest).length + 1 = (fuel + rest.length + 1) + 1 from rfl,
          Clif.runLoop_succ, hstep]
        exact ih (cs := next) rfl ht hr hc hl (agree_insert ha d v) hx

theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entry : ClifEntry f (a.profile.arguments s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + a.block.body.length + 1) cs =
      .returned [⟨.i128, a.result.eval s⟩] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entry.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128] := by
    rw [entry.func, a.signature.2]; rfl
  have hslot : cs.frame.slots = [] := by simpa [a.slots] using entry.slotIds
  have hs := a.symbolic
  cases he : bindArgs {} (a.block.params.map (·.1)) a.profile.args with
  | none => simp [he] at hs
  | some regs =>
    have hSym : symbolise a.dest regs a.block.body = some a.result := by simpa [he] using hs
    have hSeed : Agrees s regs cs.frame.regs := seed _ _ (fun _ _ h => by simp at h) he hregs
    exact sourceSteps a env p fuel a.block.body hbody hterm hr entry.callers hslot hSeed hSym

end E2E.I128Arith
