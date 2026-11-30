import FV.E2E.I128Cmp

namespace E2E.I128CmpBranch
open Backend Backend.Proof E2E.I128Cmp

inductive Kind where
  | truthy
  | cmp (cc : Clif.IntCC)

def Kind.args (k : Kind) (s : Arm.ArmState) : List Clif.Val :=
  match k with
  | .truthy => [⟨.i128, xreg 1 s ++ xreg 0 s⟩]
  | .cmp _ => arguments s

def Kind.sigParams : Kind → List Clif.AbiParam
  | .truthy => [{ ty := .i128 }]
  | .cmp _ => [{ ty := .i128 }, { ty := .i128 }]

def Kind.params (k : Kind) (x y : Clif.ValueId) : List (Clif.ValueId × Clif.Ty) :=
  match k with
  | .truthy => [(x, .i128)]
  | .cmp _ => [(x, .i128), (y, .i128)]

def Kind.clifCode (k : Kind) (x y dst ext : Clif.ValueId) : List Clif.Stmt :=
  match k with
  | .truthy => []
  | .cmp cc => [⟨[dst], .icmp cc .i128 x y⟩, ⟨[ext], .extend .uextend .i32 dst⟩]

def Kind.test (k : Kind) (x ext : Clif.ValueId) : Clif.ValueId :=
  match k with
  | .truthy => x
  | .cmp _ => ext

def Kind.clifTail : Kind → List Clif.Stmt
  | .truthy => [⟨[], .nop⟩]
  | .cmp _ => []

def Kind.fuel : Kind → Nat
  | .truthy => 3
  | .cmp _ => 4

structure Source (f : Clif.Function) where
  kind : Kind
  entry : Clif.Block
  exit : Clif.Block
  x : Clif.ValueId
  y : Clif.ValueId
  dst : Clif.ValueId
  ext : Clif.ValueId
  ne : x ≠ y ∨ (kind matches .truthy)
  blocks : f.blocks = [entry, exit]
  blockNe : entry.id ≠ exit.id
  params : entry.params = kind.params x y
  body : entry.body = kind.clifCode x y dst ext
  term : entry.term = .brif (kind.test x ext) ⟨exit.id, []⟩ ⟨exit.id, []⟩
  exitParams : exit.params = []
  exitBody : exit.body = kind.clifTail
  exitTerm : exit.term = .ret []
  slots : f.slots = []
  signature : f.sig.params = kind.sigParams ∧ f.sig.returns = []

private def admit (f : Clif.Function) (k : Kind) (b e : Clif.Block) (x y d z : Clif.ValueId) : Option (Source f) :=
  if h : (x ≠ y ∨ (k matches .truthy)) ∧ f.blocks = [b, e] ∧ b.id ≠ e.id ∧ b.params = k.params x y ∧
      b.body = k.clifCode x y d z ∧ b.term = .brif (k.test x z) ⟨e.id, []⟩ ⟨e.id, []⟩ ∧
      e.params = [] ∧ e.body = k.clifTail ∧ e.term = .ret [] ∧ f.slots = [] ∧
      f.sig.params = k.sigParams ∧ f.sig.returns = [] then
    let ⟨hne, hb, hn, hp, hi, ht, hep, hei, het, hs, ha, hr⟩ := h
    some ⟨k, b, e, x, y, d, z, hne, hb, hn, hp, hi, ht, hep, hei, het, hs, ha, hr⟩
  else none

/-- The two alternatives are syntactically the same no-argument edge to a return-only block.
In particular, deleting the branch does not depend on predicting its comparison result. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b, e] := f.blocks | none
  match b.params, b.body with
  | [(x, .i128)], [] => admit f .truthy b e x x x x
  | [(x, .i128), (y, .i128)], [⟨[d], .icmp cc .i128 ..⟩, ⟨[z], .extend .uextend .i32 _⟩] =>
    admit f (.cmp cc) b e x y d z
  | _, _ => none

theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entered : ClifEntry f (a.kind.args s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + a.kind.fuel) cs = .returned [] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.entry := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [] := by
    rw [entered.func, a.signature.2]; rfl
  have he : cs.frame.func.block? a.exit.id = some a.exit := by
    rw [entered.func]
    simp [Clif.Function.block?, a.blocks, a.blockNe]
  have hmem := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  cases hk : a.kind with
  | truthy =>
    have regs : cs.frame.regs = Clif.Regs.empty.set a.x ⟨.i128, xreg 1 s ++ xreg 0 s⟩ :=
      (Option.some.inj (by simpa only [hk, Kind.params, Kind.args, Clif.Regs.setMany, List.map_cons, List.map_nil] using hregs)).symm
    simp [hk, Kind.fuel, Clif.runLoop_succ, Clif.step, Kind.clifCode, hbody, a.body, Clif.evalInst,
      hterm, a.term, Kind.test, Clif.stepTerm, Clif.Frame.get, regs, Clif.Res.ofOption, Clif.StepResult.ofRes,
      Clif.enterBlock, he, a.exitParams, a.exitBody, Kind.clifTail, a.exitTerm, Clif.Frame.getMany,
      Clif.checkTys, Clif.Res.check, Clif.Regs.setMany, bind, Clif.Res.bind, pure, Clif.continueWith, ite_self,
      Clif.returnValues, hr, hs, hmem, entered.callers]
  | cmp cc =>
    have hn : a.x ≠ a.y := by simpa [hk] using a.ne
    have regs : cs.frame.regs = (Clif.Regs.empty.set a.x ⟨.i128, xreg 1 s ++ xreg 0 s⟩).set
        a.y ⟨.i128, xreg 3 s ++ xreg 2 s⟩ :=
      (Option.some.inj (by simpa only [hk, Kind.params, Kind.args, arguments, Clif.Regs.setMany,
        List.map_cons, List.map_nil] using hregs)).symm
    by_cases h : Clif.Sem.truthy (Clif.Sem.uextend 32
        (Clif.Sem.icmp cc (xreg 1 s ++ xreg 0 s) (xreg 3 s ++ xreg 2 s))) = true <;>
      simp [h, hk, Kind.fuel, Clif.runLoop_succ, Clif.step, Kind.clifCode, hbody, a.body, Clif.evalInst,
      hterm, a.term, Kind.test, Clif.stepTerm, Clif.Frame.get, Clif.Frame.getAs, Clif.Val.as?, regs,
      hn, Ne.symm hn, Clif.Res.ofOption, Clif.StepResult.ofRes, Clif.enterBlock, he, a.exitParams,
      a.exitBody, Kind.clifTail, a.exitTerm, Clif.Frame.getMany, Clif.checkTys, Clif.Res.check,
      Clif.Ty.width, Clif.Regs.setMany, bind, Clif.Res.bind, pure, Clif.continueWith, Clif.returnValues, ite_self,
      hr, hs, hmem, entered.callers]

private def orr : Insn := .aluRRR .orr true (.x 3) (.x 0) (.x 1)

def Kind.code : Kind → List Line
  | .truthy => [.ins orr]
  | .cmp cc => flagsFor cc Registers.arguments

private theorem linesOk (k : Kind) : ∀ ln ∈ k.code, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  cases k with
  | truthy =>
    simp only [Kind.code, List.mem_singleton] at h
    subst ln
    exact ⟨_, _, rfl, rfl⟩
  | cmp cc =>
    apply bodyLines cc Registers.arguments
    exact List.mem_append_left _ h

private theorem orrSteps (env : Env) (s : Arm.ArmState) :
    ∃ t, StepsOk env [.ins orr] s t ∧ Keeps s t := by
  let i : Arm.ArmInst := .DPR (.Logical_shifted_reg
    { sf := 1, opc := 1, shift := 0, N := 0, Rm := 1, imm6 := 0, Rn := 0, Rd := 3 })
  let t := nextPC s (Arm.w (.GPR 3#5) (xreg 0 s ||| xreg 1 s) s)
  have h : Arm.exec_inst i s = t := by
    simp (config := {decide := true}) [i, t, Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg,
      Arm.DPR.decode_op, Arm.DPR.exec_logical_shifted_reg_op, Arm.decode_shift,
      Arm.shift_reg, Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr, xreg,
      Arm.write_pc, Arm.read_pc, nextPC, Arm.w_of_w_commute (by decide : Arm.StateField.GPR 3#5 ≠ .PC)]
  refine ⟨t, stepsOne (a := i) rfl h ?_ ?_, ?_, ?_⟩
  · simp [t, nextPC, Arm.r_of_w_same]
  · simp [t, nextPC, Arm.r_of_w_different]
  · simp [t, nextPC, Arm.ArmState.mem_w_eq_mem]
  · intro f hp _ hc
    have hn : f ≠ .GPR 3#5 := fun e => hc ⟨3, e⟩
    simp [t, nextPC, Arm.r_of_w_different hp, Arm.r_of_w_different hn]

private theorem codeSteps (k : Kind) (env : Env) (s : Arm.ArmState) :
    ∃ t, StepsOk env k.code s t ∧ Keeps s t := by
  cases k with
  | truthy => exact orrSteps env s
  | cmp cc =>
    obtain ⟨t, ht, hk, _⟩ := flags_steps env (eqChain cc)
      (if swapped cc then Registers.arguments.swap else Registers.arguments) s
    exact ⟨t, ht, hk⟩

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  labels : List Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (source.kind.code ++ labels.map .label ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: tail := fa.lines.toList | none
  let ls := (tail.drop a.kind.code.length).filterMap fun | .label k => some k | _ => none
  if h : fa.lines.toList = .label l :: (a.kind.code ++ ls.map .label ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, ls, b, hb, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_cmp_branch {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (a.source.kind.args s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) (a.source.kind.code.length + 1) s
    Clif.runLoop env p (fuel + a.source.kind.fuel) cs = .returned [] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, _⟩ := leaf_run (X := X) (H := H) a.layout a.shape entry
    (linesOk a.source.kind) (good := fun _ => True)
    (fun env => let ⟨t, h, k⟩ := codeSteps a.source.kind env s; ⟨t, h, k, trivial⟩) (fun _ _ => trivial)
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128CmpBranch
