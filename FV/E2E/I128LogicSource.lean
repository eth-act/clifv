import FV.E2E.I128LogicBits
import FV.Backend.Lowering.StockI128

namespace E2E.I128Logic

open Backend

/-- The four available register pairs for consecutive ordinary i128 parameters. -/
def pairIndices : List (Fin 8 × Fin 8) := [(0, 1), (2, 3), (4, 5), (6, 7)]

def arguments (count : Nat) (s : Arm.ArmState) : List Clif.Val :=
  (pairIndices.take count).map fun (lo, hi) => ⟨.i128, xreg hi s ++ xreg lo s⟩

private def argPairs (count : Nat) : List Pair :=
  (pairIndices.take count).map fun (lo, hi) => ⟨input lo, input hi⟩

private abbrev SymRegs := Std.HashMap Nat Pair

private def bindArgs (regs : SymRegs) : List Nat → List Pair → Option SymRegs
  | [], [] => some regs
  | id :: ids, v :: vs => bindArgs (regs.insert id v) ids vs
  | _, _ => none

private inductive Op where
  | compl (x : Nat)
  | rev (x : Nat)
  | binary (op : Bin) (x y : Nat)
  | cast (flags : Clif.MemFlags) (x : Nat)
  | select (mask x y : Nat)

private def Bin.clif : Bin → Clif.BinaryOp
  | .and => .band
  | .or => .bor
  | .xor => .bxor

private def Op.inst : Op → Clif.Inst
  | .compl x => .unary .bnot .i128 x
  | .rev x => .unary .bitrev .i128 x
  | .binary op x y => .binary op.clif .i128 x y
  | .cast flags x => .bitcast .i128 flags x
  | .select m x y => .bitselect .i128 m x y

private def readStmt (st : Clif.Stmt) : Option { p : Nat × Op // st = ⟨[p.1], p.2.inst⟩ } :=
  match st with
  | ⟨[d], .unary .bnot .i128 x⟩ => some ⟨(d, .compl x), rfl⟩
  | ⟨[d], .unary .bitrev .i128 x⟩ => some ⟨(d, .rev x), rfl⟩
  | ⟨[d], .binary .band .i128 x y⟩ => some ⟨(d, .binary .and x y), rfl⟩
  | ⟨[d], .binary .bor .i128 x y⟩ => some ⟨(d, .binary .or x y), rfl⟩
  | ⟨[d], .binary .bxor .i128 x y⟩ => some ⟨(d, .binary .xor x y), rfl⟩
  | ⟨[d], .bitcast .i128 flags x⟩ => some ⟨(d, .cast flags x), rfl⟩
  | ⟨[d], .bitselect .i128 m x y⟩ => some ⟨(d, .select m x y), rfl⟩
  | _ => none

private def Op.eval (regs : SymRegs) : Op → Option Pair
  | .compl x => Pair.compl <$> regs[x]?
  | .rev x => Pair.reverse <$> regs[x]?
  | .binary op x y => do Pair.bin op (← regs[x]?) (← regs[y]?)
  | .cast _ x => regs[x]?
  | .select m x y => do Pair.select (← regs[m]?) (← regs[x]?) (← regs[y]?)

private def symbolise (dest : Nat) (regs : SymRegs) : List Clif.Stmt → Option Pair
  | [] => regs[dest]?
  | st :: rest => do
    let op ← readStmt st
    let v ← op.val.2.eval regs
    symbolise dest (regs.insert op.val.1 v) rest

structure Source (f : Clif.Function) where
  block : Clif.Block
  count : Nat
  result : Pair
  dest : Nat
  blocks : f.blocks = [block]
  slots : f.slots = []
  signature : f.sig.params = List.replicate count { ty := .i128 } ∧
    f.sig.returns = [{ ty := .i128 }]
  argCount : 1 ≤ count ∧ count ≤ 4
  term : block.term = .ret [dest]
  symbolic : (do
    let regs ← bindArgs {} (block.params.map (·.1)) (argPairs count)
    symbolise dest regs block.body) = some result

/-- Symbolically evaluate the original i128 bitwise block; same-type casts are identities. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let .ret [dst] := b.term | none
  let count := b.params.length
  if h : f.blocks = [b] ∧ f.slots = [] ∧
      (f.sig.params = List.replicate count { ty := .i128 } ∧ f.sig.returns = [{ ty := .i128 }]) ∧
      (1 ≤ count ∧ count ≤ 4) ∧ b.term = .ret [dst] then
    let ⟨hb, hs, hsig, hn, ht⟩ := h
    match he : (do
      let regs ← bindArgs {} (b.params.map (·.1)) (argPairs count)
      symbolise dst regs b.body) with
    | some out => some ⟨b, count, out, dst, hb, hs, hsig, hn, ht, he⟩
    | none => none
  else none

/-- On the admitted source signatures the native ABI puts each argument and its result in
consecutive register pairs, low half first. These are also their legalized locations. -/
theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok ((pairIndices.take a.count).map
      (fun (lo, hi) => [(.reg (.x lo), 8), (.reg (.x hi), 8)]), 0) ∧
    Stock.retLocs128 f.sig = .ok [[.x 0, .x 1]] := by
  have p := a.signature.1
  have q := a.signature.2
  have count := a.argCount
  constructor
  · unfold Stock.sigArgLocs128
    rw [p]
    have hn : a.count = 1 ∨ a.count = 2 ∨ a.count = 3 ∨ a.count = 4 := by omega
    rcases hn with h | h | h | h <;> rw [h] <;> rfl
  · unfold Stock.retLocs128
    rw [q]
    rfl

private def Agree (s : Arm.ArmState) (p : Pair) (v : Clif.Val) : Prop :=
  ∃ b : BitVec 128, v = ⟨.i128, b⟩ ∧ p.Holds s b

private def RegsAgree (s : Arm.ArmState) (regs : SymRegs) (real : Clif.Regs) : Prop :=
  ∀ x p, regs[x]? = some p → ∃ v, real x = some v ∧ Agree s p v

private theorem agree_update {s : Arm.ArmState} {r : SymRegs} {rr : Clif.Regs}
    (h : RegsAgree s r rr) (x : Nat) {p : Pair} {v : Clif.Val} (a : Agree s p v) :
    RegsAgree s (r.insert x p) (rr.set x v) := by
  intro z t hz
  by_cases e : z = x
  · subst z
    simp at hz
    subst t
    exact ⟨v, Clif.Regs.set_same .., a⟩
  · have hz' : r[z]? = some t := by
      simpa [Std.HashMap.getElem?_insert, Ne.symm e] using hz
    simpa [Clif.Regs.set, e] using h z t hz'

private theorem seed {s : Arm.ArmState} (ids : List Nat) (locs : List (Fin 8 × Fin 8))
    {regs : SymRegs} {rr rr' : Clif.Regs} {regs' : SymRegs} (h : RegsAgree s regs rr)
    (hc : bindArgs regs ids (locs.map fun (lo, hi) => ⟨input lo, input hi⟩) = some regs')
    (hr : rr.setMany ids (locs.map fun (lo, hi) => ⟨.i128, xreg hi s ++ xreg lo s⟩) = some rr') :
    RegsAgree s regs' rr' := by
  induction ids generalizing locs regs rr with
  | nil =>
    cases locs <;> simp [bindArgs] at hc hr
    rw [← hc, ← hr]; exact h
  | cons id ids ih =>
    cases locs with
    | nil => simp [bindArgs] at hc
    | cons loc locs =>
      rcases loc with ⟨lo, hi⟩
      exact ih locs (agree_update h id
        ⟨_, rfl, Pair.holds_append (input_holds s lo) (input_holds s hi)⟩) hc hr

private theorem evalOp {s : Arm.ArmState} {regs : SymRegs} {fr : Clif.Frame} {mem : Clif.Mem}
    (hs : RegsAgree s regs fr.regs) {op : Op} {t : Pair} (he : op.eval regs = some t) :
    ∃ v, Agree s t v ∧ Clif.evalInst fr mem op.inst = .ok ([v], mem) := by
  cases op with
  | compl x =>
    cases hx : regs[x]? with
    | none => simp [Op.eval, hx] at he
    | some a =>
      have eq : a.compl = t := by simpa [Op.eval, hx] using he
      subst t
      obtain ⟨_, hreg, b, rfl, ha⟩ := hs x a hx
      refine ⟨⟨.i128, ~~~b⟩, ⟨_, rfl, ha.compl⟩, ?_⟩
      simp [Op.inst, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, hreg,
        Clif.Res.ofOption, Clif.Val.as?, Clif.Sem.unary, Clif.Sem.bnot,
        bind, Clif.Res.bind, pure]
  | rev x =>
    cases hx : regs[x]? with
    | none => simp [Op.eval, hx] at he
    | some a =>
      have eq : a.reverse = t := by simpa [Op.eval, hx] using he
      subst t
      obtain ⟨_, hreg, b, rfl, ha⟩ := hs x a hx
      refine ⟨⟨.i128, b.reverse⟩, ⟨_, rfl, ha.reverse⟩, ?_⟩
      simp [Op.inst, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, hreg,
        Clif.Res.ofOption, Clif.Val.as?, Clif.Sem.unary, Clif.Sem.bitrev,
        bind, Clif.Res.bind, pure] <;> rfl
  | binary op x y =>
    cases hx : regs[x]? with
    | none => simp [Op.eval, hx] at he
    | some a =>
      cases hy : regs[y]? with
      | none => simp [Op.eval, hx, hy] at he
      | some b =>
        have eq : Pair.bin op a b = some t := by simpa [Op.eval, hx, hy] using he
        obtain ⟨_, hreg, u, rfl, ha⟩ := hs x a hx
        obtain ⟨_, hrg, v, rfl, hb⟩ := hs y b hy
        refine ⟨⟨.i128, op.eval u v⟩, ⟨_, rfl, ha.bin hb eq⟩, ?_⟩
        cases op <;> simp [Op.inst, Bin.clif, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get,
          hreg, hrg, Clif.Res.ofOption, Clif.Val.as?, Clif.BinaryOp.isShift,
          Clif.Sem.binary, Clif.Sem.band, Clif.Sem.bor, Clif.Sem.bxor, Bin.eval,
          bind, Clif.Res.bind, pure]
  | cast flags x =>
    have hx : regs[x]? = some t := he
    obtain ⟨_, hr, v, rfl, hv⟩ := hs x t hx
    refine ⟨⟨.i128, v⟩, ⟨v, rfl, hv⟩, ?_⟩
    simp [Op.inst, Clif.evalInst, Clif.Frame.get, hr, Clif.Res.ofOption, bind, Clif.Res.bind, pure]
    have hb := Clif.Sem.bitcast_scalar (src := .i128) (dst := .i128) rfl rfl rfl flags.endianness v
    exact congrArg (Clif.Val.mk .i128) hb
  | select m x y =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff] at he
    obtain ⟨pm, hm, px, hx, py, hy, ho⟩ := he
    obtain ⟨_, hregm, vm, rfl, hvm⟩ := hs m pm hm
    obtain ⟨_, hregx, vx, rfl, hvx⟩ := hs x px hx
    obtain ⟨_, hregy, vy, rfl, hvy⟩ := hs y py hy
    refine ⟨⟨.i128, Clif.Sem.bitselect vm vx vy⟩, ⟨_, rfl, hvm.select hvx hvy ho⟩, ?_⟩
    simp [Op.inst, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, hregm, hregx, hregy,
      Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure] <;> rfl

private theorem sourceSteps {f : Clif.Function} (a : Source f) {s : Arm.ArmState}
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) (body : List Clif.Stmt) {cs : Clif.State}
    {regs : SymRegs} (hb : cs.frame.body = body) (ht : cs.frame.term = a.block.term)
    (hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128]) (hc : cs.callers = [])
    (hl : cs.frame.slots = []) (ha : RegsAgree s regs cs.frame.regs)
    (he : symbolise a.dest regs body = some a.result) :
    ∃ out, Agree s a.result out ∧
      Clif.runLoop env p (fuel + body.length + 1) cs = .returned [out] cs.mem.leave := by
  induction body generalizing cs regs with
  | nil =>
    obtain ⟨_, hv, b, rfl, h⟩ := ha a.dest a.result he
    refine ⟨⟨.i128, b⟩, ⟨b, rfl, h⟩, ?_⟩
    rw [show fuel + [].length + 1 = fuel + 1 from rfl, Clif.runLoop_succ]
    simp [Clif.step, hb, ht, a.term, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
      hv, Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
      hl, hc, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  | cons st rest ih =>
    cases hd : readStmt st with
    | none => simp [symbolise, hd] at he
    | some decoded =>
      rcases decoded with ⟨⟨d, op⟩, hst⟩
      cases hv : op.eval regs with
      | none => simp [symbolise, hd, hv] at he
      | some v =>
        have hx : symbolise a.dest (regs.insert d v) rest = some a.result := by
          simpa [symbolise, hd, hv] using he
        obtain ⟨real, hagree, hEval⟩ := evalOp ha hv
        let next : Clif.State := { cs with frame := { cs.frame with
          regs := cs.frame.regs.set d real, body := rest } }
        obtain ⟨out, hOut, hRun⟩ := ih (cs := next) rfl ht hr hc hl
          (agree_update ha d hagree) hx
        refine ⟨out, hOut, ?_⟩
        have hstep : Clif.step env p cs = .next next := by
          rw [Clif.step_inst env p cs st rest hb (by rw [hst]; cases op <;> simp [Op.inst])
            (by rw [hst]; cases op <;> simp [Op.inst]), hst, hEval]
          rfl
        rw [show fuel + (st :: rest).length + 1 = (fuel + rest.length + 1) + 1 from rfl,
          Clif.runLoop_succ, hstep]
        exact hRun

/-- A checked symbolic result describes the original CLIF return, for all ABI arguments. -/
theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entry : ClifEntry f (arguments a.count s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    ∃ bits, a.result.Holds s bits ∧
      Clif.runLoop env p (fuel + a.block.body.length + 1) cs =
        .returned [⟨.i128, bits⟩] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entry.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128] := by
    rw [entry.func, a.signature.2]; rfl
  have hslot : cs.frame.slots = [] := by simpa [a.slots] using entry.slotIds
  have hs := a.symbolic
  cases he : bindArgs {} (a.block.params.map (·.1)) (argPairs a.count) with
  | none => simp [he] at hs
  | some regs =>
    have hSym : symbolise a.dest regs a.block.body = some a.result := by simpa [he] using hs
    have hSeed : RegsAgree s regs cs.frame.regs :=
      seed _ (pairIndices.take a.count) (fun _ _ h => by simp at h) he hregs
    obtain ⟨_, ⟨bits, rfl, h⟩, hRun⟩ := sourceSteps a env p fuel a.block.body hbody hterm hr
      entry.callers hslot hSeed hSym
    exact ⟨bits, h, hRun⟩

end E2E.I128Logic
