import FV.E2E.I128Bmask
import FV.E2E.I128CondConsumers
import FV.Backend.Lowering.StockI128

namespace E2E.I128SplitLeaf
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

inductive Position where | first | second
  deriving DecidableEq

inductive Half where | low | high
  deriving DecidableEq

def Position.types : Position → Clif.Ty × Clif.Ty
  | .first => (.i128,.i64)
  | .second => (.i64,.i128)

def Position.param (p : Position) (x y : Clif.ValueId) : Clif.ValueId :=
  match p with | .first => x | .second => y

def Position.args (p : Position) (s : Arm.ArmState) : List Clif.Val :=
  match p with
  | .first => [Width.w128.read 0 s, Width.w64.read 2 s]
  | .second => [Width.w64.read 0 s, Width.w128.read 2 s]

def Half.pick (h : Half) (lo hi : Clif.ValueId) : Clif.ValueId :=
  match h with | .low => lo | .high => hi

def reg : Position → Half → Gpr
  | .first,.low => 0 | .first,.high => 1 | .second,.low => 2 | .second,.high => 3

structure Source (f : Clif.Function) where
  pos : Position
  half : Half
  block : Clif.Block
  x : Clif.ValueId
  y : Clif.ValueId
  lo : Clif.ValueId
  hi : Clif.ValueId
  argsDistinct : x ≠ y
  halvesDistinct : lo ≠ hi
  blocks : f.blocks = [block]
  params : block.params = [(x,pos.types.1),(y,pos.types.2)]
  body : block.body = [⟨[lo,hi], .isplit .i128 (pos.param x y)⟩]
  ret : block.term = .ret [half.pick lo hi]
  slots : f.slots = []
  signature : f.sig.params = [{ty := pos.types.1},{ty := pos.types.2}] ∧ f.sig.returns = [{ty := .i64}]

/-- The second i128 argument is started at an even GPR, including when the preceding scalar
occupied x0. Neither fixture in the call suite needs a callee or hooks. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x,tx),(y,ty)] := b.params | none
  let p ← match tx, ty with | .i128,.i64 => some .first | .i64,.i128 => some .second | _,_ => none
  let [⟨[lo,hi], .isplit .i128 _⟩] := b.body | none
  let .ret [z] := b.term | none
  let side ← if z = lo then some Half.low else if z = hi then some Half.high else none
  if h : x ≠ y ∧ lo ≠ hi ∧ f.blocks = [b] ∧ b.params = [(x,p.types.1),(y,p.types.2)] ∧
      b.body = [⟨[lo,hi], .isplit .i128 (p.param x y)⟩] ∧ b.term = .ret [side.pick lo hi] ∧
      f.slots = [] ∧ f.sig.params = [{ty := p.types.1},{ty := p.types.2}] ∧ f.sig.returns = [{ty := .i64}] then
    let ⟨hxy,hne,hb,hp,hi',ht,hs,ha,hr⟩ := h
    some ⟨p,side,b,x,y,lo,hi,hxy,hne,hb,hp,hi',ht,hs,ha,hr⟩
  else none

theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok ((match a.pos with
      | .first => [[(.reg (.x 0),8),(.reg (.x 1),8)],[(.reg (.x 2),8)]]
      | .second => [[(.reg (.x 0),8)],[(.reg (.x 2),8),(.reg (.x 3),8)]]),0) ∧
      Stock.retLocs128 f.sig = .ok [[.x 0]] := by
  constructor
  · unfold Stock.sigArgLocs128
    rw [a.signature.1]
    cases a.pos <;> rfl
  · unfold Stock.retLocs128 sigRets
    rw [a.signature.1,a.signature.2]
    cases a.pos <;> rfl

theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entered : ClifEntry f (a.pos.args s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 2) cs = .returned [Width.w64.read (reg a.pos a.half).val s] cs.mem.leave := by
  obtain ⟨b,hb,hbody,hterm,_,hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?,a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i64] := by
    rw [entered.func,a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  obtain ⟨pos,side,_,x,y,lo,hi,hxy,hne,_,_,hi',ht,_,_⟩ := a
  cases pos <;> cases side
  all_goals
    simp [Position.args, Position.types, Clif.Regs.setMany] at hregs
    simp [Clif.runLoop_succ, Clif.step, hbody, hi', Position.param, Clif.evalInst,
      Clif.Frame.get, Clif.Frame.getAs, Clif.Val.as?, ← hregs, Clif.Res.ofOption, bind,
      Clif.Res.bind, pure, Width.read, Width.bits, Width.ty, hxy, Ne.symm hxy,
      Clif.Sem.isplit, Clif.Ty.half?, Clif.Ty.width, Clif.continueWith,
      BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right,
      hterm, ht, Half.pick, hne, Clif.stepTerm, Clif.Frame.getMany, Clif.returnValues,
      Clif.checkTys, hs, hr, hm, entered.callers, reg] <;>
      exact congrArg (fun v : BitVec 64 => (⟨.i64,v⟩ : Clif.Val))
        (by first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_append_eq_left)

def code (p : Position) (h : Half) : List Line :=
  if reg p h = 0 then [] else [.ins (movReg 0 (reg p h))]

private theorem linesOk (p : Position) (h : Half) : ∀ ln ∈ code p h, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln hl
  unfold code at hl
  split at hl
  · simp at hl
  · simp only [List.mem_singleton] at hl
    subst ln
    exact ⟨_,_,rfl,rfl⟩

private theorem codeSteps (e : Env) (s : Arm.ArmState) (p : Position) (h : Half) :
    ∃ t, StepsOk e (code p h) s t ∧ Keeps s t ∧ Width.w64.read 0 t = Width.w64.read (reg p h).val s := by
  unfold code
  split
  · rename_i hn
    refine ⟨s,rfl,⟨rfl, fun _ _ _ _ => rfl⟩,?_⟩
    rw [hn]
    rfl
  · refine ⟨_,movReg_steps e s 0 _,put_keeps 0 _ _,?_⟩
    exact congrArg (fun x => (⟨.i64,x⟩ : Clif.Val)) (put_same 0 _ s)

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (code source.pos source.half ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (code a.pos a.half ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a,l,b,hb,h,hc.1,hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_split_leaf {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (a.source.pos.args s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) ((code a.source.pos a.source.half).length + 1) s
    Clif.runLoop env p (fuel + 2) cs = .returned [Width.w64.read 0 final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret,mem,program,he⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (linesOk a.source.pos a.source.half)
    (fun e => codeSteps e s a.source.pos a.source.half)
    (good := fun t => Width.w64.read 0 t = Width.w64.read (reg a.source.pos a.source.half).val s)
    (fun _ h => by rw [Width.read_pc]; exact h)
  rw [he]
  refine ⟨a.source.run entered env p fuel,ret,mem,program,?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128SplitLeaf
