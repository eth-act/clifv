import FV.E2E.I128Cmp
import FV.Backend.Proof.RegallocMem
import FV.Backend.Proof.RefinesInsts2

namespace E2E.I128CmpExtend
open Backend Backend.Proof

inductive Kind where
  | wide (cc : Clif.IntCC)
  | wordEq

def Kind.ty : Kind → Clif.Ty
  | .wide _ => .i128 | .wordEq => .i32

def Kind.retTy : Kind → Clif.Ty
  | .wide _ => .i32 | .wordEq => .i128

def Kind.cc : Kind → Clif.IntCC
  | .wide cc => cc | .wordEq => .eq

def Kind.args (s : Arm.ArmState) : Kind → List Clif.Val
  | .wide _ => I128Cmp.arguments s
  | .wordEq => [⟨.i32, (xreg 0 s).setWidth 32⟩, ⟨.i32, (xreg 1 s).setWidth 32⟩]

private def Kind.test (s : Arm.ArmState) : Kind → Bool
  | .wide cc => Clif.Sem.intcc cc (xreg 1 s ++ xreg 0 s) (xreg 3 s ++ xreg 2 s)
  | .wordEq => Clif.Sem.intcc .eq ((xreg 0 s).setWidth 32) ((xreg 1 s).setWidth 32)

def Kind.result (k : Kind) (s : Arm.ArmState) : Clif.Val :=
  ⟨k.retTy, Clif.Sem.uextend k.retTy.width (Clif.Sem.bool8 (k.test s))⟩

def Kind.returned (s : Arm.ArmState) : Kind → Clif.Val
  | .wide _ => ⟨.i32, (xreg 0 s).setWidth 32⟩
  | .wordEq => ⟨.i128, xreg 1 s ++ xreg 0 s⟩

structure Source (f : Clif.Function) where
  kind : Kind
  block : Clif.Block
  x : Nat
  y : Nat
  dst : Nat
  ext : Nat
  ne : x ≠ y
  blocks : f.blocks = [block]
  params : block.params = [(x, kind.ty), (y, kind.ty)]
  body : block.body = [⟨[dst], .icmp kind.cc kind.ty x y⟩, ⟨[ext], .extend .uextend kind.retTy dst⟩]
  term : block.term = .ret [ext]
  slots : f.slots = []
  signature : f.sig.params = [{ ty := kind.ty }, { ty := kind.ty }] ∧ f.sig.returns = [{ ty := kind.retTy }]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x, _), (y, _)] := b.params | none
  let [⟨[d], .icmp cc ty ..⟩, ⟨[e], .extend .uextend ..⟩] := b.body | none
  let kind ← match ty, cc with | .i128, _ => some (.wide cc) | .i32, .eq => some .wordEq | _, _ => none
  if h : x ≠ y ∧ f.blocks = [b] ∧ b.params = [(x, kind.ty), (y, kind.ty)] ∧
      b.body = [⟨[d], .icmp kind.cc kind.ty x y⟩, ⟨[e], .extend .uextend kind.retTy d⟩] ∧
      b.term = .ret [e] ∧ f.slots = [] ∧ f.sig.params = [{ ty := kind.ty }, { ty := kind.ty }] ∧
      f.sig.returns = [{ ty := kind.retTy }] then
    let ⟨hn, hb, hp, hi, ht, hs, ha, hr⟩ := h
    some ⟨kind, b, x, y, d, e, hn, hb, hp, hi, ht, hs, ⟨ha, hr⟩⟩
  else none

private theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f (a.kind.args s) cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 3) cs = .returned [a.kind.result s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [a.kind.retTy] := by
    rw [entered.func, a.signature.2]; rfl
  let v : Clif.Val := ⟨.i8, Clif.Sem.bool8 (a.kind.test s)⟩
  let rest : List Clif.Stmt := [⟨[a.ext], .extend .uextend a.kind.retTy a.dst⟩]
  let u : Clif.State := { cs with frame := { cs.frame with regs := cs.frame.regs.set a.dst v, body := rest } }
  let t : Clif.State := { u with frame := { u.frame with regs := u.frame.regs.set a.ext (a.kind.result s), body := [] } }
  have first : Clif.step env p cs = .next u := by
    cases hk : a.kind with
    | wide cc =>
      rw [hk] at hregs
      have regs : cs.frame.regs = (Clif.Regs.empty.set a.x ⟨.i128, xreg 1 s ++ xreg 0 s⟩).set
          a.y ⟨.i128, xreg 3 s ++ xreg 2 s⟩ := (Option.some.inj hregs).symm
      simp [Clif.step, hbody, a.body, hk, Kind.cc, Kind.ty, Kind.retTy, Clif.evalInst, Clif.Frame.get,
        Clif.Frame.getAs, regs, a.ne, Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure,
        Clif.continueWith, u, v, rest, Kind.test, Clif.Sem.icmp] <;> rfl
    | wordEq =>
      rw [hk] at hregs
      have regs : cs.frame.regs = (Clif.Regs.empty.set a.x ⟨.i32, (xreg 0 s).setWidth 32⟩).set
          a.y ⟨.i32, (xreg 1 s).setWidth 32⟩ := (Option.some.inj hregs).symm
      simp [Clif.step, hbody, a.body, hk, Kind.cc, Kind.ty, Kind.retTy, Clif.evalInst, Clif.Frame.get,
        Clif.Frame.getAs, regs, a.ne, Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure,
        Clif.continueWith, u, v, rest, Kind.test, Clif.Sem.icmp] <;> rfl
  have second : Clif.step env p u = .next t := by
    cases hk : a.kind <;> simp [Clif.step, Clif.evalInst, Clif.Frame.get, Clif.Regs.set, Clif.Res.ofOption,
      Clif.Res.check, Clif.continueWith, bind, Clif.Res.bind, pure, Clif.Ty.width, hk, Kind.retTy,
      Kind.result, t, u, v, rest] <;> rfl
  have third : Clif.step env p t = .done [a.kind.result s] cs.mem.leave := by
    simp [t, u, Clif.step, hterm, a.term, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
      Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
      Kind.result, hs, entered.callers, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  rw [show fuel + 3 = ((fuel + 1) + 1) + 1 from rfl, Clif.runLoop_succ, first]
  change Clif.runLoop env p ((fuel + 1) + 1) u = _
  rw [Clif.runLoop_succ, second]
  change Clif.runLoop env p (fuel + 1) t = _
  rw [Clif.runLoop_succ, third]

private def narrow (r : I128Cmp.Gpr) : Insn := .bfm .uBfm false (.x 0) (.x r) 0 7
private def clearHigh : Insn := .movWide .movZ true (.x 1) ⟨0, 0⟩

def Kind.code (r : I128Cmp.Gpr) : Kind → List Line
  | .wide cc => I128Cmp.body cc
  | .wordEq => [.ins (I128Cmp.sub32 0 1), .ins (.cset (.x r) .eq), .ins (narrow r), .ins clearHigh]

private theorem code_lines (k : Kind) (r : I128Cmp.Gpr) :
    ∀ ln ∈ k.code r, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  cases k with
  | wide cc => exact I128Cmp.bodyLines cc _
  | wordEq =>
    intro ln h
    simp only [Kind.code, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> subst ln <;> exact ⟨_, _, rfl, rfl⟩

private def write (d : BitVec 5) (v : BitVec 64) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR d) v s)

private theorem write_steps {env : Env} {i : Insn} {ai : Arm.ArmInst} {s : Arm.ArmState}
    {d : I128Cmp.Gpr} {v : BitVec 64} (enc : i.toArmInst env = .ok ai)
    (exec : Arm.exec_inst ai s = write (I128Cmp.rn d) v s) :
    StepsOk env [.ins i] s (write (I128Cmp.rn d) v s) ∧ I128Cmp.Keeps s (write (I128Cmp.rn d) v s) := by
  refine ⟨I128Cmp.stepsOne enc exec ?_ ?_, ⟨?_, ?_⟩⟩
  · simp [write, Arm.r_of_w_same]
  · simp [write, Arm.r_of_w_different]
  · simp [write, Arm.ArmState.mem_w_eq_mem]
  · intro f hp _ hi
    have hd : f ≠ .GPR (I128Cmp.rn d) := fun e => hi ⟨d, e⟩
    simp [write, Arm.r_of_w_different hp, Arm.r_of_w_different hd]

private theorem narrow_steps (env : Env) (r : I128Cmp.Gpr) (s : Arm.ArmState) :
    let t := write 0#5 ((xreg r s).setWidth 8 |>.setWidth 64) s
    StepsOk env [.ins (narrow r)] s t ∧ I128Cmp.Keeps s t := by
  let n := I128Cmp.rn r
  let i : Arm.ArmInst := .DPI (.Bitfield { sf := 0, opc := 2, N := 0, immr := 0, imms := 7, Rn := n, Rd := 0 })
  have bound : r.val ≤ 30 := by have := r.isLt; omega
  have enc : (narrow r).toArmInst env = .ok i := by
    simp [narrow, Insn.toArmInst, Insn.armFields, Reg.encZR, bound, i, n, I128Cmp.rn,
      bind, Except.bind, pure, Except.pure] <;> rfl
  apply write_steps (d := 0) enc
  refine (exec_bfm32 2#2 (.inr rfl) 0 7 (by decide) (by decide) n 0#5 s).trans ?_
  simp (config := {decide := true}) [Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr,
    Arm.read_pc, Arm.write_pc, write, bfmVal, ofNat5_ne31 bound, n, I128Cmp.rn, xreg,
    BitVec.setWidth_setWidth_of_le]

private theorem clear_steps (env : Env) (s : Arm.ArmState) :
    StepsOk env [.ins clearHigh] s (write 1#5 0 s) ∧ I128Cmp.Keeps s (write 1#5 0 s) := by
  obtain ⟨_, enc, run⟩ := LoadConstant.exec_movWide (n := 1) (c := 0) (i := 0)
    (by decide) (by decide) .movZ (.inl rfl) true (by decide) env
  apply write_steps (d := 1) enc
  exact run s

private theorem code_steps (k : Kind) (r : I128Cmp.Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ t, StepsOk env (k.code r) s t ∧ I128Cmp.Keeps s t ∧ k.returned t = k.result s := by
  cases k with
  | wide cc =>
    obtain ⟨t, st, keep, hv⟩ := I128Cmp.bodyStepsWord env s cc I128Cmp.Registers.arguments
    refine ⟨t, st, keep, ?_⟩
    change (⟨.i32, (xreg 0 t).setWidth 32⟩ : Clif.Val) = (Kind.wide cc).result s
    change xreg 0 t = (if (Kind.wide cc).test s then 1#64 else 0#64) at hv
    rw [hv]
    unfold Kind.result
    cases (Kind.wide cc).test s <;> rfl
  | wordEq =>
    let flags := cmpFlags ((xreg 0 s).setWidth 32) ((xreg 1 s).setWidth 32)
    let u := I128Cmp.withFlags s flags
    have hcc : Arm.ConditionHolds Cond.eq.bits u = Kind.wordEq.test s :=
      (conditionHolds_write_pstate ..).trans (condOn_cmp_32 .eq ..)
    obtain ⟨t, cset, keep, hv⟩ := I128Cmp.cset_steps_into { env with pc := env.pc + 4 } .eq u r
    let w := (xreg r t).setWidth 8 |>.setWidth 64
    let v := write 0#5 w t
    let q := write 1#5 0 v
    obtain ⟨nb, nk⟩ := narrow_steps { env with pc := env.pc + 8 } r t
    obtain ⟨zb, zk⟩ := clear_steps { env with pc := env.pc + 12 } v
    have htail : StepsOk { env with pc := env.pc + 8 } [.ins (narrow r), .ins clearHigh] t q :=
      StepsOk.append nb (by
        simpa only [List.length_cons, List.length_nil, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, v, q, w] using zb)
    have hbody : StepsOk env (Kind.wordEq.code r) s q := by
      exact StepsOk.append (I128Cmp.sub32_steps env 0 1 s)
        (StepsOk.append cset (by simpa [Nat.add_assoc] using htail))
    refine ⟨q, hbody, ((I128Cmp.keeps_flags s flags).trans keep).trans (nk.trans zk), ?_⟩
    have lo : xreg 0 q = w := by simp [q, v, xreg, write, Arm.r_of_w_different, Arm.r_of_w_same]
    have hi : xreg 1 q = 0 := by simp [q, xreg, write, Arm.r_of_w_different, Arm.r_of_w_same]
    change (⟨.i128, xreg 1 q ++ xreg 0 q⟩ : Clif.Val) = Kind.wordEq.result s
    rw [lo, hi]
    simp only [w, hv, I128Cmp.cond, hcc]
    unfold Kind.result
    cases Kind.wordEq.test s <;> rfl

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  r : I128Cmp.Gpr
  bin : FnBin
  label : Lbl
  shape : fa.lines.toList = .label label :: (source.kind.code r ++ [.ins .ret])
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: code := fa.lines.toList | none
  let r ← match a.kind, code with
    | .wide _, _ => some 0
    | .wordEq, _ :: .ins (.cset (.x r) .eq) none :: _ => if h : r < 19 then some ⟨r, h⟩ else none
    | _, _ => none
  if h : fa.lines.toList = .label l :: (a.kind.code r ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hn : b.relocs = [] ∧ b.traps = [] then some ⟨a, r, b, l, h, hb, hn.1, hn.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_cmp_extend {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (a.source.kind.args s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) ((a.source.kind.code a.r).length + 1) s
    Clif.runLoop env p (fuel + 3) cs = .returned [a.source.kind.returned final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, bits⟩ := I128Cmp.leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (code_lines a.source.kind a.r)
    (fun env => code_steps a.source.kind a.r env s) (good := fun t => a.source.kind.returned t = a.source.kind.result s)
    (fun _ h => by cases hk : a.source.kind <;> simpa [hk, Kind.returned, xreg, Arm.r_of_w_different] using h)
  rw [bits]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128CmpExtend
