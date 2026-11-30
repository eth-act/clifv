import FV.E2E.I128CondConsumers
import FV.E2E.I128Bmask

namespace E2E.I128Extrema
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

inductive Kind where | smin | umin | smax | umax

def Kind.op : Kind → Clif.BinaryOp
  | .smin => .smin | .umin => .umin | .smax => .smax | .umax => .umax

private def classify : Clif.BinaryOp → Option Kind
  | .smin => some .smin | .umin => some .umin | .smax => some .smax | .umax => some .umax
  | _ => none

def Kind.cc : Kind → Clif.IntCC
  | .smin => .slt | .umin => .ult | .smax => .sgt | .umax => .ugt

def KinEval (k : Kind) (s : Arm.ArmState) : Clif.Val :=
  ⟨.i128, Clif.Sem.binary k.op (xreg 1 s ++ xreg 0 s) (xreg 3 s ++ xreg 2 s)⟩

private theorem Kind.choice (k : Kind) (x y : BitVec 128) :
    (if Clif.Sem.intcc k.cc x y then x else y) = Clif.Sem.binary k.op x y := by
  by_cases he : x = y
  · subst y
    cases k <;> simp [Kind.op, Kind.cc, Clif.Sem.binary, Clif.Sem.smin, Clif.Sem.smax,
      Clif.Sem.umin, Clif.Sem.umax] <;> exact ite_self _
  · have hs : x.toInt ≠ y.toInt := fun e => he (BitVec.toInt_inj.mp e)
    have hu : x.toNat ≠ y.toNat := fun e => he (BitVec.eq_of_toNat_eq e)
    cases k <;> simp only [Kind.cc, Kind.op, Clif.Sem.binary, Clif.Sem.intcc, Clif.Sem.smin,
      Clif.Sem.umin, Clif.Sem.smax, Clif.Sem.umax, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule,
      decide_eq_true_eq] <;> split <;> split <;> first | rfl | omega

structure Source (f : Clif.Function) where
  kind : Kind
  block : Clif.Block
  x : Clif.ValueId
  y : Clif.ValueId
  dst : Clif.ValueId
  ne : x ≠ y
  blocks : f.blocks = [block]
  params : block.params = [(x, .i128), (y, .i128)]
  body : block.body = [⟨[dst], .binary kind.op .i128 x y⟩]
  ret : block.term = .ret [dst]
  slots : f.slots = []
  signature : f.sig.params = [{ ty := .i128 }, { ty := .i128 }] ∧ f.sig.returns = [{ ty := .i128 }]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x, .i128), (y, .i128)] := b.params | none
  let [⟨[d], .binary op .i128 ..⟩] := b.body | none
  let k ← classify op
  if h : x ≠ y ∧ f.blocks = [b] ∧ b.params = [(x, .i128), (y, .i128)] ∧
      b.body = [⟨[d], .binary k.op .i128 x y⟩] ∧ b.term = .ret [d] ∧ f.slots = [] ∧
      f.sig.params = [{ ty := .i128 }, { ty := .i128 }] ∧ f.sig.returns = [{ ty := .i128 }] then
    let ⟨hn, hb, hp, hi, ht, hs, ha, hr⟩ := h
    some ⟨k, b, x, y, d, hn, hb, hp, hi, ht, hs, ha, hr⟩
  else none

private theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f (arguments s) cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 2) cs = .returned [KinEval a.kind s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = (Clif.Regs.empty.set a.x ⟨.i128, xreg 1 s ++ xreg 0 s⟩).set
      a.y ⟨.i128, xreg 3 s ++ xreg 2 s⟩ := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  have hn : a.kind.op.isShift = false := by cases a.kind <;> rfl
  simp [Clif.runLoop_succ, Clif.step, hbody, a.body, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, regs,
    Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure, Clif.continueWith, a.ne, Ne.symm a.ne,
    hn, KinEval, hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany, Clif.checkTys, Clif.returnValues,
    hr, hs, hm, entered.callers]

def code (k : Kind) : List Line :=
  flagsFor k.cc Registers.arguments ++ pairSelect Registers.arguments (cond k.cc)

private theorem linesOk (k : Kind) : ∀ ln ∈ code k, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  rcases List.mem_append.mp h with h | h
  · exact bodyLines k.cc Registers.arguments ln (List.mem_append_left _ h)
  · simp only [pairSelect, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩

private theorem codeSteps (e : Env) (s : Arm.ArmState) (k : Kind) :
    ∃ t, StepsOk e (code k) s t ∧ Keeps s t ∧ Width.w128.read 0 t = KinEval k s := by
  let args := Registers.arguments
  obtain ⟨u, hu, hku, hr, hc⟩ := flagsFor_steps e s k.cc args
  obtain ⟨t, ht, hkt, hb⟩ := pairSelect_steps {e with pc := e.pc + 4 * (flagsFor k.cc args).length}
    u args (cond k.cc) (by decide) (by decide)
  refine ⟨t, StepsOk.append hu ht, hku.trans hkt, ?_⟩
  rw [hc, hr args.xl, hr args.xh, hr args.yl, hr args.yh, k.choice] at hb
  exact congrArg (fun v => (⟨.i128, v⟩ : Clif.Val)) hb

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (code source.kind ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (code a.kind ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, b, hb, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_extrema {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) ((code a.source.kind).length + 1) s
    Clif.runLoop env p (fuel + 2) cs = .returned [Width.w128.read 0 final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, he⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (linesOk a.source.kind) (fun e => codeSteps e s a.source.kind)
    (good := fun t => Width.w128.read 0 t = KinEval a.source.kind s)
    (fun _ h => by rw [Width.read_pc]; exact h)
  rw [he]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128Extrema
