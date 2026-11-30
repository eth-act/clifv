import FV.E2E.I128SplitLeaf

namespace E2E.I128SplitLeaf.Concat
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

def arguments (s : Arm.ArmState) : List Clif.Val := [Width.w64.read 0 s, Width.w64.read 1 s]

structure Source (f : Clif.Function) where
  block : Clif.Block
  x : Nat
  y : Nat
  wide : Nat
  lo : Nat
  hi : Nat
  neArgs : x ≠ y
  neHalves : lo ≠ hi
  blocks : f.blocks = [block]
  params : block.params = [(x, .i64), (y, .i64)]
  body : block.body = [⟨[wide], .iconcat .i64 x y⟩, ⟨[lo, hi], .isplit .i128 wide⟩]
  term : block.term = .ret [lo, hi]
  slots : f.slots = []
  signature : f.sig.params = [{ty := .i64}, {ty := .i64}] ∧ f.sig.returns = [{ty := .i64}, {ty := .i64}]

/-- The two returned halves must appear in the same order as the incoming scalar arguments. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x, .i64), (y, .i64)] := b.params | none
  let [⟨[w], .iconcat .i64 ..⟩, ⟨[l, h], .isplit .i128 _⟩] := b.body | none
  if e : x ≠ y ∧ l ≠ h ∧ f.blocks = [b] ∧ b.params = [(x, .i64), (y, .i64)] ∧
      b.body = [⟨[w], .iconcat .i64 x y⟩, ⟨[l, h], .isplit .i128 w⟩] ∧ b.term = .ret [l, h] ∧
      f.slots = [] ∧ f.sig.params = [{ty := .i64}, {ty := .i64}] ∧ f.sig.returns = [{ty := .i64}, {ty := .i64}] then
    let ⟨hxy, hlh, hb, hp, hi, ht, hs, ha, hr⟩ := e
    some ⟨b, x, y, w, l, h, hxy, hlh, hb, hp, hi, ht, hs, ⟨ha, hr⟩⟩
  else none

private theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entered : ClifEntry f (arguments s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 3) cs = .returned (arguments s) cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = (Clif.Regs.empty.set a.x (Width.w64.read 0 s)).set a.y (Width.w64.read 1 s) :=
    (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i64, .i64] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  simp [Clif.runLoop_succ, Clif.step, hbody, a.body, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs,
    Clif.Val.as?, regs, Clif.Res.ofOption, bind, Clif.Res.bind, pure, Width.read, Width.bits, Width.ty,
    a.neArgs, a.neHalves, Clif.Sem.iconcat, Clif.Ty.double?, Clif.Sem.isplit, Clif.Ty.half?, Clif.Ty.width,
    Clif.continueWith, Clif.Regs.setMany,
    hterm, a.term, Clif.stepTerm, Clif.Frame.getMany, Clif.returnValues, Clif.checkTys, hs, hr, hm,
    entered.callers, arguments]
  exact ⟨congrArg (fun v : BitVec 64 => (⟨.i64, v⟩ : Clif.Val)) BitVec.extractLsb'_append_eq_right,
    congrArg (fun v : BitVec 64 => (⟨.i64, v⟩ : Clif.Val)) BitVec.extractLsb'_append_eq_left⟩

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = [.label entry, .ins .ret]
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = [.label l, .ins .ret] then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, b, hb, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_concat_split {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) 1 s
    Clif.runLoop env p (fuel + 3) cs = .returned (arguments final) cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, he⟩ := leaf_run (X := X) (H := H) (body := []) (labels := [])
    a.layout (by simpa using a.shape) entry (by simp)
    (fun _ => ⟨s, rfl, ⟨rfl, fun _ _ _ _ => rfl⟩, rfl⟩)
    (good := fun t => arguments t = arguments s)
    (fun _ h => by simpa only [arguments, Width.read_pc] using h)
  change arguments (runX (ArmStepX X H fa) 1 s) = arguments s at he
  change (runX (ArmStepX X H fa) 1 s).mem = s.mem at mem
  rw [he]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128SplitLeaf.Concat
