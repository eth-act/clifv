import FV.E2E.I128Bmask

namespace E2E.I128Select
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

inductive Predicate where
  | argument
  | immediate (cc : Clif.IntCC) (imm : Nat)

def Predicate.supported (p : Predicate) (w : Width) : Prop :=
  match p with
  | .argument => w = .w8 ∨ w = .w128
  | .immediate cc imm => imm < 4096 ∧ imm < 2^w.ty.width ∧
      ((w = .w8 ∨ w = .w16) → signedCC cc = false)

instance (p : Predicate) (w : Width) : Decidable (p.supported w) := by
  cases p <;> unfold Predicate.supported <;> infer_instance

def literal (w : Width) (k : Nat) : BitVec w.ty.width :=
  match w with
  | .w128 => (BitVec.ofNat 64 k).zeroExtend 128
  | .w8 | .w16 | .w32 | .w64 => BitVec.ofNat _ k

def Predicate.eval (p : Predicate) (w : Width) (s : Arm.ArmState) : Bool :=
  match p with
  | .argument => Clif.Sem.truthy (w.bits 0 s)
  | .immediate cc imm => Clif.Sem.intcc cc (w.bits 0 s) (literal w imm)

def rhsReg (w : Width) : Nat := if w = .w128 then 4 else 3

def arguments (i o : Width) (s : Arm.ArmState) : List Clif.Val :=
  [i.read 0 s, o.read 2 s, o.read (rhsReg o) s]

def result (o : Width) (p : Bool) (s : Arm.ArmState) : Clif.Val :=
  if p then o.read 2 s else o.read (rhsReg o) s

def Predicate.fuel (p : Predicate) (w : Width) : Nat :=
  match p with
  | .argument => 2
  | .immediate .. => if w = .w128 then 5 else 4

def Selector (guarded : Bool) (o : Width) (c x y : Clif.ValueId) : Clif.Inst :=
  if guarded then .selectSpectreGuard o.ty c x y else .select o.ty c x y

private def pre (p : Predicate) (w : Width) (c lit wide cmp : Clif.ValueId) : List Clif.Stmt :=
  match p with
  | .argument => []
  | .immediate cc imm =>
    if w = .w128 then
      [⟨[lit], .iconst .i64 (BitVec.ofNat 64 imm)⟩, ⟨[wide], .extend .uextend .i128 lit⟩,
       ⟨[cmp], .icmp cc .i128 c wide⟩]
    else
      [⟨[lit], .iconst w.ty (literal w imm)⟩, ⟨[cmp], .icmp cc w.ty c lit⟩]

private def selectorCode (p : Predicate) (g : Bool) (i o : Width) (c x y l e q r : Clif.ValueId) : List Clif.Stmt :=
  pre p i c l e q ++ [⟨[r], Selector g o (match p with | .argument => c | .immediate .. => q) x y⟩]

private def Fresh (c x y t : Clif.ValueId) : Prop := c ≠ t ∧ x ≠ t ∧ y ≠ t
private instance (c x y t : Clif.ValueId) : Decidable (Fresh c x y t) := by unfold Fresh; infer_instance

structure Source (csdb : Bool) (f : Clif.Function) where
  pred : Predicate
  guarded : Bool
  barrier : guarded = true → csdb = false
  input : Width
  output : Width
  supported : pred.supported input
  block : Clif.Block
  c : Clif.ValueId
  x : Clif.ValueId
  y : Clif.ValueId
  lit : Clif.ValueId
  wide : Clif.ValueId
  cmp : Clif.ValueId
  dst : Clif.ValueId
  distinct : c ≠ x ∧ c ≠ y ∧ x ≠ y
  fresh : Fresh c x y lit ∧ Fresh c x y wide ∧ Fresh c x y cmp
  blocks : f.blocks = [block]
  params : block.params = [(c, input.ty), (x, output.ty), (y, output.ty)]
  body : block.body = selectorCode pred guarded input output c x y lit wide cmp dst
  ret : block.term = .ret [dst]
  slots : f.slots = []
  signature : f.sig.params = [{ty := input.ty}, {ty := output.ty}, {ty := output.ty}] ∧ f.sig.returns = [{ty := output.ty}]

private def parsePrefix (w : Width) (is : List Clif.Stmt) (c x y : Clif.ValueId) :
    Option (Predicate × Clif.ValueId × Clif.ValueId × Clif.ValueId) :=
  match is with
  | [] =>
    let fresh := max c (max x y) + 1
    some (.argument, fresh, fresh, fresh)
  | [⟨[l], .iconst _ k⟩, ⟨[q], .icmp cc _ _ _⟩] =>
    if w = .w128 then none else some (.immediate cc k.toNat, l, l, q)
  | [⟨[l], .iconst .i64 k⟩, ⟨[e], .extend .uextend .i128 _⟩, ⟨[q], .icmp cc .i128 _ _⟩] =>
    if w = .w128 then some (.immediate cc k.toNat, l, e, q) else none
  | _ => none

/-- CSDB affects only `select_spectre_guard`. A guarded function is not admitted with
`use_csdb=true`, because this checker certifies only the artifact with no barrier. -/
def checkSource (csdb : Bool) (f : Clif.Function) : Option (Source csdb f) := do
  let [b] := f.blocks | none
  let [(c, iw), (x, ow), (y, _)] := b.params | none
  let i ← Width.ofTy iw
  let o ← Width.ofTy ow
  guard (i == .w128 || o == .w128)
  let ⟨[r], ins⟩ ← b.body.getLast? | none
  let guarded ← match ins with
    | .select .. => some false
    | .selectSpectreGuard .. => some true
    | _ => none
  let (p, l, e, q) ← parsePrefix i b.body.dropLast c x y
  if h : (guarded = true → csdb = false) ∧ p.supported i ∧ (c ≠ x ∧ c ≠ y ∧ x ≠ y) ∧
      (Fresh c x y l ∧ Fresh c x y e ∧ Fresh c x y q) ∧ f.blocks = [b] ∧
      b.params = [(c, i.ty), (x, o.ty), (y, o.ty)] ∧ b.body = selectorCode p guarded i o c x y l e q r ∧
      b.term = .ret [r] ∧ f.slots = [] ∧ f.sig.params = [{ty := i.ty}, {ty := o.ty}, {ty := o.ty}] ∧
      f.sig.returns = [{ty := o.ty}] then
    let ⟨hg, hs, hd, hf, hb, hp, hi, ht, hslots, hpa, hre⟩ := h
    some ⟨p, guarded, hg, i, o, hs, b, c, x, y, l, e, q, r, hd, hf, hb, hp, hi, ht, hslots, hpa, hre⟩
  else none

private theorem truth_bool8 (b : Bool) : Clif.Sem.truthy (Clif.Sem.bool8 b) = b := by cases b <;> rfl

private theorem val_ite (ty : Clif.Ty) (b : Bool) (x y : BitVec ty.width) :
    (⟨ty, if b then x else y⟩ : Clif.Val) = if b then ⟨ty, x⟩ else ⟨ty, y⟩ := by
  cases b <;> rfl

theorem Source.run {csdb : Bool} {f : Clif.Function} (a : Source csdb f) {s : Arm.ArmState} {cs : Clif.State}
    (entered : ClifEntry f (arguments a.input a.output s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + a.pred.fuel a.input) cs =
      .returned [result a.output (a.pred.eval a.input s) s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = ((Clif.Regs.empty.set a.c (a.input.read 0 s)).set a.x (a.output.read 2 s)).set
      a.y (a.output.read (rhsReg a.output) s) := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [a.output.ty] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  obtain ⟨hcx, hcy, hxy⟩ := a.distinct
  obtain ⟨⟨hcl, hxl, hyl⟩, ⟨hce, hxe, hye⟩, ⟨hcq, hxq, hyq⟩⟩ := a.fresh
  obtain ⟨pred, guarded, _, i, o, _, _, _, _, _, _, _, _, _, _, _, _, _, bodyShape, retShape, _, _⟩ := a
  cases pred <;> cases guarded <;> cases i
  all_goals
    simp [regs, hs, hr, hm, hbody, hterm, entered.callers,
      hcx, hcy, hxy, hcl, hxl, hyl, hce, hxe, hye, hcq, hxq, hyq,
      Clif.runLoop_succ, Predicate.fuel, Predicate.eval, selectorCode, pre, Selector,
      Clif.step, bodyShape, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, Clif.Val.as?, Width.read, Clif.Res.ofOption,
      bind, Clif.Res.bind, pure, Clif.continueWith, Clif.returnValues, retShape, Clif.stepTerm, Clif.Frame.getMany,
      Clif.checkTys, Clif.Res.check, Clif.Sem.icmp, Clif.Sem.select, Clif.Sem.uextend, Width.ty, Clif.Ty.width,
      literal, result, truth_bool8] <;> first | rfl | exact val_ite _ _ _ _

end E2E.I128Select
