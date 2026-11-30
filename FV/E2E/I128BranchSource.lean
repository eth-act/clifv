import FV.E2E.I128Bmask
import FV.Backend.Lowering.StockI128

namespace E2E.I128BranchLeaf
open Backend Backend.Proof E2E.I128Cond

structure Exit (b : Clif.Block) where
  bits : BitVec 8
  ret : Clif.ValueId
  params : b.params = []
  body : b.body = [⟨[ret], .iconst .i8 bits⟩]
  term : b.term = .ret [ret]

private def checkExit (b : Clif.Block) : Option (Exit b) := do
  let [⟨[d], .iconst .i8 k⟩] := b.body | none
  if h : b.params = [] ∧ b.body = [⟨[d], .iconst .i8 k⟩] ∧ b.term = .ret [d] then
    some ⟨k,d,h.1,h.2.1,h.2.2⟩
  else none

structure Source (f : Clif.Function) where
  entry : Clif.Block
  yes : Clif.Block
  no : Clif.Block
  x : Clif.ValueId
  fEntry : f.entry? = some entry
  lookupYes : f.block? yes.id = some yes
  lookupNo : f.block? no.id = some no
  distinct : yes.id ≠ no.id
  params : entry.params = [(x,.i128)]
  body : entry.body = []
  term : entry.term = .brif x ⟨yes.id,[]⟩ ⟨no.id,[]⟩
  exitYes : Exit yes
  exitNo : Exit no
  slots : f.slots = []
  signature : f.sig.params = [{ty := .i128}] ∧ f.sig.returns = [{ty := .i8}]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let b ← f.entry?
  let [(x,.i128)] := b.params | none
  let .brif _ t e := b.term | none
  let y ← f.block? t.block
  let n ← f.block? e.block
  let ey ← checkExit y
  let en ← checkExit n
  if h : f.entry? = some b ∧ f.block? y.id = some y ∧ f.block? n.id = some n ∧ y.id ≠ n.id ∧
      b.params = [(x,.i128)] ∧ b.body = [] ∧ b.term = .brif x ⟨y.id,[]⟩ ⟨n.id,[]⟩ ∧
      f.slots = [] ∧ f.sig.params = [{ty := .i128}] ∧ f.sig.returns = [{ty := .i8}] then
    let ⟨hb,hy,hn,hd,hp,hi,ht,hs,ha,hr⟩ := h
    some ⟨b,y,n,x,hb,hy,hn,hd,hp,hi,ht,ey,en,hs,ha,hr⟩
  else none

theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok ([[(.reg (.x 0),8),(.reg (.x 1),8)]],0) ∧
      Stock.retLocs128 f.sig = .ok [[.x 0]] := by
  constructor
  · unfold Stock.sigArgLocs128
    rw [a.signature.1]
    rfl
  · unfold Stock.retLocs128 sigRets
    rw [a.signature.1,a.signature.2]
    rfl

def args (s : Arm.ArmState) : List Clif.Val := [Width.w128.read 0 s]

def branchTest (s : Arm.ArmState) : Bool := Clif.Sem.truthy (xreg 1 s ++ xreg 0 s)

def Source.result {f : Clif.Function} (a : Source f) (s : Arm.ArmState) : Clif.Val :=
  ⟨.i8, if branchTest s then a.exitYes.bits else a.exitNo.bits⟩

theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entered : ClifEntry f (args s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 3) cs = .returned [a.result s] cs.mem.leave := by
  obtain ⟨b,hb,hbody,hterm,_,hregs⟩ := entered.entry
  rw [a.fEntry] at hb
  obtain rfl := Option.some.inj hb
  rw [a.params] at hregs
  have regs : cs.frame.regs = Clif.Regs.empty.set a.x (Width.w128.read 0 s) := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i8] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  have hy : cs.frame.func.block? a.yes.id = some a.yes := entered.func.symm ▸ a.lookupYes
  have hn : cs.frame.func.block? a.no.id = some a.no := entered.func.symm ▸ a.lookupNo
  by_cases h : branchTest s = true
  all_goals
    simp only [branchTest] at h
    simp [Clif.runLoop_succ, Clif.step, hbody, a.body, hterm, a.term, Clif.stepTerm,
      Clif.StepResult.ofRes, Clif.Frame.get, regs, Clif.Res.ofOption, Clif.enterBlock, hy, hn,
      Clif.Frame.getMany, Clif.Regs.setMany, Clif.checkTys, Clif.Res.check, bind, Clif.Res.bind,
      pure, Width.read, Width.bits, Width.ty, Clif.Ty.width, branchTest, result, h,
      a.exitYes.params, a.exitYes.body, a.exitYes.term, a.exitNo.params, a.exitNo.body, a.exitNo.term,
      Clif.evalInst, Clif.continueWith, Clif.returnValues, hs, hr, hm, entered.callers] <;> rfl

end E2E.I128BranchLeaf
