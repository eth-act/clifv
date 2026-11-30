import FV.E2E.Compose
import FV.Backend.Proof.IselFmaRule3
import FV.Backend.Proof.IselMemRun

/-!
# Whole single-block scalar FMA leaves

The two body shapes in `isa/aarch64/fma.clif` with a second-multiplicand `fneg`, at f32 and f64.
The source executes the negations and a permitted FMA step; the retained code executes the typed
argument prelude, folded instruction, and typed return. No dead negation needs a VCode register.
-/

namespace E2E.FmaLeaf

open Backend Backend.Proof Backend.Proof.Driver

inductive Width where
  | f32 | f64

@[simp] def Width.ty : Width → Clif.Ty
  | .f32 => .f32
  | .f64 => .f64

private def Width.neg : (w : Width) → BitVec w.ty.width → BitVec w.ty.width
  | .f32, a => IEEE.neg .b32 a
  | .f64, a => IEEE.neg .b64 a

/-- The source addend value, and the `fma` result ID, respectively. -/
def addend (both : Bool) : Nat := if both then 4 else 2
def resultId (both : Bool) : Nat := if both then 5 else 4

def foldOp (both : Bool) : FPUOp3 := if both then .nMAdd else .mSub

private def negY (w : Width) : Clif.Stmt := ⟨[3], .float .fneg w.ty [1]⟩
private def negZ (w : Width) : Clif.Stmt := ⟨[4], .float .fneg w.ty [2]⟩
private def fmaStmt (w : Width) (both : Bool) : Clif.Stmt :=
  ⟨[resultId both], .float .fma w.ty [0, 3, addend both]⟩

def block (w : Width) (both : Bool) : Clif.Block :=
  { id := 0, params := [(0, w.ty), (1, w.ty), (2, w.ty)]
    body := negY w :: (if both then [negZ w] else []) ++ [fmaStmt w both]
    term := .ret [resultId both] }

def args (w : Width) (x y z : BitVec w.ty.width) : List Clif.Val :=
  [⟨w.ty, x⟩, ⟨w.ty, y⟩, ⟨w.ty, z⟩]

private def entryRegs (w : Width) (x y z : BitVec w.ty.width) : Clif.Regs :=
  ((Clif.Regs.empty.set 0 ⟨w.ty, x⟩).set 1 ⟨w.ty, y⟩).set 2 ⟨w.ty, z⟩

private def afterY (s : Clif.State) (w : Width) (both : Bool) (y : BitVec w.ty.width) : Clif.State :=
  { s with frame := { s.frame with
      regs := s.frame.regs.set 3 ⟨w.ty, w.neg y⟩
      body := (if both then [negZ w] else []) ++ [fmaStmt w both] } }

private def beforeFma (s : Clif.State) (w : Width) (both : Bool) (y z : BitVec w.ty.width) :
    Clif.State :=
  let sy := afterY s w both y
  if both then
    { sy with frame := { sy.frame with
        regs := sy.frame.regs.set 4 ⟨w.ty, w.neg z⟩
        body := [fmaStmt w both] } }
  else sy

private def addendBits (w : Width) (both : Bool) (z : BitVec w.ty.width) : BitVec w.ty.width :=
  if both then w.neg z else z

private theorem beforeFma_args (s : Clif.State) (w : Width) (both : Bool)
    (x y z : BitVec w.ty.width) (hregs : s.frame.regs = entryRegs w x y z) :
    (beforeFma s w both y z).frame.getMany [0, 3, addend both] =
      .ok (args w x (w.neg y) (addendBits w both z)) := by
  cases both <;> simp [beforeFma, afterY, addend, addendBits, args, entryRegs, hregs,
    Clif.Frame.getMany, Clif.Frame.get, Clif.Regs.set, Clif.Res.ofOption, bind, Clif.Res.bind,
    pure]

private theorem beforeFma_body (s : Clif.State) (w : Width) (both : Bool) (y z : BitVec w.ty.width) :
    (beforeFma s w both y z).frame.body = [fmaStmt w both] := by
  cases both <;> rfl

private theorem beforeFma_mem (s : Clif.State) (w : Width) (both : Bool) (y z : BitVec w.ty.width) :
    (beforeFma s w both y z).mem = s.mem := by
  cases both <;> rfl

private theorem source_return {env : Clif.Env} {cp : Clif.Program} {s : Clif.State} {w : Width}
    {both : Bool} {x y z r : BitVec w.ty.width} (hregs : s.frame.regs = entryRegs w x y z)
    (hbody : s.frame.body = (block w both).body) (hterm : s.frame.term = (block w both).term)
    (hcallers : s.callers = []) (hslots : s.frame.slots = [])
    (hret : Clif.AbiParam.tys s.frame.func.sig.returns = [w.ty]) (fuel : Nat)
    (hstep : Clif.StepFma env cp (beforeFma s w both y z)
      (Clif.continueWith (beforeFma s w both y z) [] [resultId both] [⟨w.ty, r⟩] s.mem)) :
    Clif.RunLoopFma env cp (fuel + (block w both).body.length + 1) s
      (.returned [⟨w.ty, r⟩] s.mem.leave) := by
  have hfilter : s.mem.allocs.filter (fun _ => true) = s.mem.allocs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  have retStep (t : Clif.State) (ht : t.frame.term = .ret [resultId both]) (htc : t.callers = [])
      (hts : t.frame.slots = []) (hty : Clif.AbiParam.tys t.frame.func.sig.returns = [w.ty]) :
      Clif.step env cp { t with frame := { t.frame with
        regs := t.frame.regs.set (resultId both) ⟨w.ty, r⟩, body := [] }, mem := s.mem } =
        .done [⟨w.ty, r⟩] s.mem.leave := by
    simp [Clif.step, Clif.stepTerm, ht, htc, hts, hty, Clif.returnValues, Clif.checkTys,
      Clif.Frame.getMany, Clif.Frame.get, Clif.Res.ofOption, bind, Clif.Res.bind, pure,
      Clif.Res.check, Clif.Mem.free, hfilter]
  have first : Clif.StepFma env cp s (.next (afterY s w both y)) := by
    have hs : Clif.step env cp s = .next (afterY s w both y) := by
      rw [Clif.step, hbody]
      cases w <;> simp [block, negY, afterY, Clif.evalInst, Clif.Frame.getMany, Clif.Frame.get,
        hregs, entryRegs, Clif.Regs.set, Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.evalFloat,
        Clif.FSem.unary, Clif.FSem.lift1, Clif.Val.at, Clif.Val.as?, Clif.continueWith, Width.neg]
    rw [← hs]
    exact .deterministic
  let t := beforeFma s w both y z
  let u : Clif.State := { t with frame := { t.frame with
    regs := t.frame.regs.set (resultId both) ⟨w.ty, r⟩, body := [] }, mem := s.mem }
  have hu : Clif.step env cp u = .done [⟨w.ty, r⟩] s.mem.leave := by
    apply retStep
    all_goals cases both <;> assumption
  have done : Clif.StepFma env cp u (.done [⟨w.ty, r⟩] s.mem.leave) := by
    rw [← hu]
    exact .deterministic
  have fromFma : Clif.RunLoopFma env cp (fuel + 2) t (.returned [⟨w.ty, r⟩] s.mem.leave) :=
    .next hstep (.done done)
  cases both
  · exact .next first fromFma
  · have second : Clif.StepFma env cp (afterY s w true y) (.next t) := by
      have hs : Clif.step env cp (afterY s w true y) = .next t := by
        cases w <;> simp [t, Clif.step, beforeFma, afterY, negZ, Clif.evalInst, Clif.Frame.getMany,
          Clif.Frame.get, hregs, entryRegs, Clif.Regs.set, Clif.Res.ofOption, bind, Clif.Res.bind,
          pure, Clif.evalFloat, Clif.FSem.unary, Clif.FSem.lift1, Clif.Val.at, Clif.Val.as?,
          Clif.continueWith, Width.neg]
      rw [← hs]
      exact .deterministic
    exact .next first (.next second fromFma)

/-- Fixed-register entry and return pseudo-instructions, using the float ABI. -/
def argRegs : List (Reg × Reg) :=
  [(.vreg 0 .float, .v 0), (.vreg 1 .float, .v 1), (.vreg 2 .float, .v 2)]

def retRegs (d : Nat) : List (Reg × Reg) := [(.vreg d .float, .v 0)]

/-- The retained instruction, with the source registers numbered as in `block`. -/
def retainedInst (d : Nat) (w : Width) (both : Bool) (cx cy cz : RegClass) : MInst :=
  .fpuRRRR (foldOp both) (fmaSize w.ty.width) (.vreg d .float)
    (.vreg 0 cx) (.vreg 1 cy) (.vreg 2 cz)

def foldedInst (ctx : Ctx) (d : Nat) (w : Width) (both : Bool) : MInst :=
  retainedInst d w both (valClassOf ctx 0) (valClassOf ctx 1) (valClassOf ctx 2)

private def seeded (w : Arm.ArmState) (ρ : Nat → CV) : Nat → CV :=
  upd (upd (upd ρ 0 (regVal w (.v 0))) 1 (regVal w (.v 1))) 2 (regVal w (.v 2))

private theorem mem_leave_of_sameWorld {F : BitVec 64 → Prop} {syms} {cm : Clif.Mem}
    {a b : Arm.ArmState} (hm : MemRel F syms cm a) (hw : SameWorld F b a) :
    MemRel F syms cm.leave b := by
  refine ⟨?_, ?_, ?_⟩
  · intro n v hv hb
    simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
    have hF := (hm.valid n 1 hv).2 0 (by omega)
    simp only [Nat.add_zero] at hF
    simpa only [Arm.read_mem, Arm.read_store, hw.2.1 _ hF] using hm.bytes n v hv hb
  · simpa only [Clif.Mem.leave_valid] using hm.valid
  · simpa only [Clif.Mem.leave_symbols] using hm.symbols

def helperRule (both : Bool) : Isle.Rule :=
  if both then Isle.Aarch64.rule_lower_635 else Isle.Aarch64.rule_lower_633

open Isle.Interp Isle.Aarch64 in
/-- A real selected helper branch supplies the emission. The context's folded second
operand is the negation of the original parameter `v1`. -/
theorem emit_of_selected_rule {p : Isle.Program} (hp : Data p) {ctx : Ctx} {f : Clif.Function}
    (hctx : CtxInvT f ctx) {cfg : Isle.Config} (hc : cfg.checkOverlap = false)
    (defined : FnegDef ctx 3 1) {w : Width} {both : Bool} {m n : Nat}
    {st mid st' : LState × Array Isle.RuleId} {e : Env V} {v : V}
    (matched : (matchRule p (sem ctx) cfg (m + 20) (helperRule both)
      [.ty (.float w.ty.width), .value 0, .value 3, .value 2]).run st = .ok (some e, mid))
    (evaluated : (evalExpr p (sem ctx) cfg (n + 120) (helperRule both).rhs e).run mid =
      .ok (some v, st')) :
    Fpu3Res ctx (foldOp both) w.ty.width 0 1 2 st.1 st'.1 v := by
  have hw : w.ty.width = 32 ∨ w.ty.width = 64 := by cases w <;> decide
  have selected : ∃ a, FnegDef ctx 3 a ∧ Fpu3Res ctx (foldOp both) w.ty.width 0 a 2 st.1 st'.1 v := by
    cases both
    · exact rule633_fpu3 hp hctx hc hw matched evaluated
    · exact rule635_fpu3 hp hctx hc hw matched evaluated
  obtain ⟨a, ⟨j, info, hj, hi, hd⟩, emitted⟩ := selected
  obtain ⟨j', info', hj', hi', hd'⟩ := defined
  rw [hj] at hj'
  cases hj'
  rw [hi] at hi'
  cases hi'
  have ha : a = 1 := by simpa using hd.symm.trans hd'
  subst a
  exact emitted

/-- Whole-leaf CLIF/VCode simulation from the checked retained block. The proof reads the
actual instruction, not the route the compiler took to emit it. -/
theorem returns_of_block {f : Clif.Function} {w : Width} {both : Bool} {d : Nat} {cx cy cz : RegClass}
    {vc : VCode} {vb : VBlock} (entryBlock : vc.blocks[0]? = some vb)
    (code : vb.insts = #[.args argRegs, retainedInst d w both cx cy cz, .rets (retRegs d)])
    (blocks : f.blocks = [block w both]) (slots : f.slots = [])
    (returns : Clif.AbiParam.tys f.sig.returns = [w.ty])
    (locations : locsOf f.sig = [.reg (.v 0), .reg (.v 1), .reg (.v 2)])
    {F : BitVec 64 → Prop} {syms} {isem : Sem} (refines : Refines F isem) (driver : DriverSem isem)
    {env : Clif.Env} {cp : Clif.Program} {s : Clif.State} {world : Arm.ArmState} {ρ : Nat → CV}
    {x y z : BitVec w.ty.width} (entered : ClifEntry f (args w x y z) s)
    (arguments : ArgsAtEntry F f.sig (args w x y z) world) (mem : MemRel F syms s.mem world)
    (fuel : Nat) :
    ∃ r out world', Clif.RunLoopFma env cp (fuel + (block w both).body.length + 1) s
        (.returned [⟨w.ty, r⟩] s.mem.leave) ∧
      VReturns vc isem ρ world (retRegs d) [out] world' ∧
      VHolds ⟨w.ty, r⟩ out ∧ MemRel F syms s.mem.leave world' := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have hb' : b = block w both := by simpa [Clif.Function.entry?, blocks] using hb.symm
  subst b
  have hregs' : s.frame.regs = entryRegs w x y z := (Option.some.inj hregs).symm
  have hslots : s.frame.slots = [] := by simpa [slots] using entered.slotIds
  have hret : Clif.AbiParam.tys s.frame.func.sig.returns = [w.ty] := by rwa [entered.func]
  have hx : (seeded world ρ 0).setWidth w.ty.width = x :=
    arguments (.reg (.v 0)) ⟨w.ty, x⟩ (by rw [locations]; simp [args])
  have hy : (seeded world ρ 1).setWidth w.ty.width = y :=
    arguments (.reg (.v 1)) ⟨w.ty, y⟩ (by rw [locations]; simp [args])
  have hz : (seeded world ρ 2).setWidth w.ty.width = z :=
    arguments (.reg (.v 2)) ⟨w.ty, z⟩ (by rw [locations]; simp [args])
  have hwidth : (w.ty = .f32 ∧ w.ty.width = 32) ∨ (w.ty = .f64 ∧ w.ty.width = 64) := by
    cases w; exact .inl ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩
  have hop : foldOp both = .mSub ∨ foldOp both = .nMAdd := by cases both <;> simp [foldOp]
  have hm : Clif.FSem.lift1 IEEE.neg w.ty (w.neg y) = some ((seeded world ρ 1).setWidth w.ty.width) := by
    rw [hy]
    cases w <;> exact congrArg some (ieee_neg_neg _ _)
  have ha : if negA (foldOp both) then
      Clif.FSem.lift1 IEEE.neg w.ty (addendBits w both z) =
        some ((seeded world ρ 2).setWidth w.ty.width)
      else (seeded world ρ 2).setWidth w.ty.width = addendBits w both z := by
    rw [hz]
    cases both
    · rfl
    · cases w <;> exact congrArg some (ieee_neg_neg _ _)
  obtain ⟨r, out, hprun, hvalue, hstep⟩ :=
    fmaRule3_step_on_regs (env := env) (cp := cp) refines hwidth hop
      (d := d) (cn := cx) (cm := cy) (ca := cz)
      (beforeFma_body s w both y z) (beforeFma_args s w both x y z hregs') hx hm ha
  rw [beforeFma_mem] at hstep
  have hargsRun : seqRun isem [.args argRegs] ρ world = some (.fall (seeded world ρ) world) :=
    seqRun_isem_one (i := .args argRegs) (by rfl) (driver.args argRegs world) rfl
  obtain ⟨wfma, hfma, hsame⟩ := hprun world
  have prefixRun := seqRun_append_fall' isem hargsRun hfma
  have segment : SegAt vb 0 [.args argRegs, retainedInst d w both cx cy cz] := by
    intro j hj
    rw [code]
    rcases j with _ | _ | j
    · rfl
    · rfl
    · simp at hj; omega
  have hpath := seqRun_fall_star entryBlock segment (by rw [code]; change 2 < 3; decide) prefixRun
  obtain ⟨wf, hfinish, hsame'⟩ := refines (.rets (retRegs d)) [out] wfma [] wfma (ctl := .ret) rfl
  refine ⟨r, out, wf, source_return hregs' hbody hterm entered.callers hslots hret fuel hstep,
    ?_, hvalue, mem_leave_of_sameWorld mem (hsame'.trans' hsame)⟩
  refine ⟨0, 2, upd (seeded world ρ) d out, wfma, vb, _, [], hpath, entryBlock, ?_, rfl, ?_, hfinish⟩
  · rw [code]; rfl
  · simp [vuses, Operand.isUse, OpSpec.fixedUse, upd]

/-- Compose the FMA leaf with the existing preparation and register-level correctness
layers. The Arm return register holds the identical concrete result to a permitted CLIF run. -/
theorem arm_returns {vc vcp : VCode} {af : AFunc} {fb : FnBin}
    {sem : Arm.ArmState → Sem} {F : Arm.ArmState → BitVec 64 → Prop} {K : Nat}
    {astep : Arm.ArmState → Arm.ArmState} {base ra : BitVec 64} {machine world : Arm.ArmState}
    (entry : AbiEntry fb base ra machine) (stack : StackAvail K af machine)
    (body : BodyEntry af machine world) (prepare : PrepareCorrect (sem machine) vc vcp)
    (registers : RegLevelCorrectEx sem F K astep vcp af fb)
    {env : Clif.Env} {cp : Clif.Program} {s : Clif.State} {w : Width} {both : Bool}
    {syms : String → Option Nat} {d fuel : Nat}
    (leaf : ∀ ρ, ∃ r out world', Clif.RunLoopFma env cp (fuel + (block w both).body.length + 1) s
        (.returned [⟨w.ty, r⟩] s.mem.leave) ∧
      VReturns vc (sem machine) ρ world (retRegs d) [out] world' ∧
      VHolds ⟨w.ty, r⟩ out ∧ MemRel (F machine) syms s.mem.leave world') :
    ∃ r n, Clif.RunLoopFma env cp (fuel + (block w both).body.length + 1) s
        (.returned [⟨w.ty, r⟩] s.mem.leave) ∧
      ArmRet ra machine (runX astep n machine) ∧
      VHolds ⟨w.ty, r⟩ (regVal (runX astep n machine) (.v 0)) ∧
      MemAgree s.mem.leave (runX astep n machine) := by
  obtain ⟨ρ, simulated⟩ := registers base ra machine entry stack world body
  obtain ⟨r, out, w', hsource, hv, hval, hmem⟩ := leaf ρ
  have hp := (prepare ρ world).1 _ _ _ hv
  obtain ⟨n, hret, hregs, hframe⟩ := simulated.1 _ _ _ hp
  refine ⟨r, n, hsource, hret, ?_, memAgree_of hmem hframe⟩
  rw [hregs 0 (.vreg d .float) (.v 0) out rfl rfl]
  exact hval

end E2E.FmaLeaf
