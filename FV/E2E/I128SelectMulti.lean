import FV.E2E.I128CondConsumers
import FV.E2E.I128Bmask

namespace E2E.I128SelectMulti
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

def arguments (s : Arm.ArmState) : List Clif.Val :=
  [Width.w64.read 0 s, Width.w64.read 1 s, Width.w128.read 2 s, Width.w128.read 4 s]

private def compareRegs : Registers := ⟨4, 5, 2, 3⟩

def predicate (cc : Clif.IntCC) (s : Arm.ArmState) : Bool :=
  Clif.Sem.intcc cc (xreg 5 s ++ xreg 4 s) (xreg 3 s ++ xreg 2 s)

def results (b : Bool) (s : Arm.ArmState) : List Clif.Val :=
  [⟨.i64, if b then xreg 1 s else xreg 0 s⟩, ⟨.i8, Clif.Sem.bool8 b⟩]

private def stmts (cc : Clif.IntCC) (elseVal thenVal rhs lhs cmp dst : Clif.ValueId) : List Clif.Stmt :=
  [⟨[cmp], .icmp cc .i128 lhs rhs⟩, ⟨[dst], .select .i64 cmp thenVal elseVal⟩]

structure Source (f : Clif.Function) where
  cc : Clif.IntCC
  block : Clif.Block
  elseVal : Clif.ValueId
  thenVal : Clif.ValueId
  rhs : Clif.ValueId
  lhs : Clif.ValueId
  cmp : Clif.ValueId
  dst : Clif.ValueId
  distinct : [elseVal, thenVal, rhs, lhs, cmp, dst].Nodup
  blocks : f.blocks = [block]
  params : block.params = [(elseVal, .i64), (thenVal, .i64), (rhs, .i128), (lhs, .i128)]
  body : block.body = stmts cc elseVal thenVal rhs lhs cmp dst
  ret : block.term = .ret [dst, cmp]
  slots : f.slots = []
  signature : f.sig.params = [{ty := .i64}, {ty := .i64}, {ty := .i128}, {ty := .i128}] ∧
    f.sig.returns = [{ty := .i64}, {ty := .i8}]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(e, .i64), (t, .i64), (r, .i128), (l, .i128)] := b.params | none
  let [⟨[c], .icmp cc .i128 ..⟩, ⟨[d], .select .i64 ..⟩] := b.body | none
  if h : [e,t,r,l,c,d].Nodup ∧ f.blocks = [b] ∧ b.params = [(e,.i64),(t,.i64),(r,.i128),(l,.i128)] ∧
      b.body = stmts cc e t r l c d ∧ b.term = .ret [d,c] ∧ f.slots = [] ∧
      f.sig.params = [{ty := .i64}, {ty := .i64}, {ty := .i128}, {ty := .i128}] ∧
      f.sig.returns = [{ty := .i64}, {ty := .i8}] then
    let ⟨hn,hb,hp,hi,ht,hs,ha,hr⟩ := h
    some ⟨cc,b,e,t,r,l,c,d,hn,hb,hp,hi,ht,hs,ha,hr⟩
  else none

private theorem truth_bool8 (b : Bool) : Clif.Sem.truthy (Clif.Sem.bool8 b) = b := by cases b <;> rfl

private theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f (arguments s) cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 3) cs = .returned (results (predicate a.cc s) s) cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = (((Clif.Regs.empty.set a.elseVal (Width.w64.read 0 s)).set
      a.thenVal (Width.w64.read 1 s)).set a.rhs (Width.w128.read 2 s)).set a.lhs (Width.w128.read 4 s) :=
    (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i64,.i8] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  have h := a.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at h
  obtain ⟨⟨e1,e2,e3,e4,_⟩,⟨t1,t2,t3,_⟩,⟨r1,_,_⟩,⟨l1,_⟩,c1⟩ := h
  simp [Clif.runLoop_succ, Clif.step, hbody, a.body, stmts, Clif.evalInst, Clif.Frame.get,
    Clif.Frame.getAs, Clif.Val.as?, Width.read, Width.bits, Width.ty, Clif.Ty.width, regs,
    Clif.Res.ofOption, bind, Clif.Res.bind,
    pure, Clif.continueWith, Clif.Sem.icmp, Clif.Sem.select, truth_bool8, predicate, results, e1,e2,e3,e4,t1,t2,t3,
    r1,l1,c1, hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany, Clif.returnValues, hr, Clif.checkTys, hs, hm,
    entered.callers] <;> rfl

private def flags (cc : Clif.IntCC) : List Line := flagsFor cc compareRegs

def code (cc : Clif.IntCC) : List Line :=
  [.ins (movReg 14 1)] ++ flags cc ++ [.ins (csetInt 1 cc)] ++ flags cc ++ [.ins (csel 0 14 0 (cond cc))]

private theorem linesOk (cc : Clif.IntCC) : ∀ ln ∈ code cc, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  simp only [code, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((h | h) | h) | h) | h
  all_goals first | (subst ln; exact ⟨_, _, rfl, rfl⟩) | exact bodyLines cc compareRegs ln (List.mem_append_left _ h)

private theorem flags_len (cc : Clif.IntCC) : (flags cc).length = 2 := rfl

private theorem compareRegs_ne (q : Gpr)
    (hq : q = compareRegs.xl ∨ q = compareRegs.xh ∨ q = compareRegs.yl ∨ q = compareRegs.yh) :
    rn q ≠ rn 14 ∧ rn q ≠ rn 1 := by
  rcases hq with rfl | rfl | rfl | rfl <;> decide

private theorem codeSteps (e : Env) (s : Arm.ArmState) (cc : Clif.IntCC) :
    ∃ t, StepsOk e (code cc) s t ∧ Keeps s t ∧ [Width.w64.read 0 t, Width.w8.read 1 t] = results (predicate cc s) s := by
  let v := put 14 (xreg 1 s) s
  let b := predicate cc s
  let m := if b then 1#64 else 0#64
  let c := cond cc
  have hm := movReg_steps e s 14 1
  obtain ⟨u, hu, hku, ru, cu⟩ := flagsFor_steps {e with pc := e.pc+4} v cc compareRegs
  have b0 (q : Gpr) (hq : q = compareRegs.xl ∨ q = compareRegs.xh ∨ q = compareRegs.yl ∨ q = compareRegs.yh) :
      xreg q.val v = xreg q.val s := put_other (compareRegs_ne q hq).1 _ s
  have a0 := b0 _ (.inl rfl)
  have a1 := b0 _ (.inr (.inl rfl))
  have a2 := b0 _ (.inr (.inr (.inl rfl)))
  have a3 := b0 _ (.inr (.inr (.inr rfl)))
  rw [a0,a1,a2,a3] at cu
  have c1 : Arm.ConditionHolds c.bits u = b := cu
  let w := put 1 m u
  have hw := csetInt_steps {e with pc := e.pc+12} u 1 cc
  rw [c1] at hw
  obtain ⟨z,hz,hkz,rz,cz⟩ := flagsFor_steps {e with pc := e.pc+16} w cc compareRegs
  have bw (q : Gpr) (hq : q = compareRegs.xl ∨ q = compareRegs.xh ∨ q = compareRegs.yl ∨ q = compareRegs.yh) :
      xreg q.val w = xreg q.val s :=
    (put_other (compareRegs_ne q hq).2 _ u).trans ((ru q).trans (b0 q hq))
  rw [bw _ (.inl rfl), bw _ (.inr (.inl rfl)), bw _ (.inr (.inr (.inl rfl))), bw _ (.inr (.inr (.inr rfl)))] at cz
  have c2 : Arm.ConditionHolds c.bits z = b := cz
  have z14 : xreg 14 z = xreg 1 s := (rz 14).trans ((put_other (q := 14) (by decide) m u).trans
    ((ru 14).trans (put_same 14 (xreg 1 s) s)))
  have z0 : xreg 0 z = xreg 0 s := (rz 0).trans ((put_other (q := 0) (by decide) m u).trans
    ((ru 0).trans (put_other (q := 0) (by decide) (xreg 1 s) s)))
  have z1 : xreg 1 z = m := (rz 1).trans (put_same 1 m u)
  let o := if b then xreg 1 s else xreg 0 s
  let t := put 0 o z
  have ht := csel_steps {e with pc := e.pc+24} z 0 14 0 c
  change StepsOk _ _ z (put 0 (if Arm.ConditionHolds c.bits z then xreg 14 z else xreg 0 z) z) at ht
  rw [c2,z14,z0] at ht
  have hM : StepsOk e [.ins (movReg 14 1)] s v := hm
  have hU := StepsOk.append hM hu
  have hW := StepsOk.append hU (by simpa only [List.length_append, List.length_cons, List.length_nil,
    show (flagsFor cc compareRegs).length = 2 from flags_len cc, Nat.reduceAdd, Nat.reduceMul] using hw)
  have hZ := StepsOk.append hW (by simpa only [List.length_append, List.length_cons, List.length_nil,
    show (flagsFor cc compareRegs).length = 2 from flags_len cc, Nat.reduceAdd, Nat.reduceMul] using hz)
  have hT := StepsOk.append hZ (by simpa only [List.length_append, List.length_cons, List.length_nil,
    show (flagsFor cc compareRegs).length = 2 from flags_len cc, Nat.reduceAdd, Nat.reduceMul] using ht)
  refine ⟨t, hT, ((((put_keeps 14 (xreg 1 s) s).trans hku).trans
    (put_keeps 1 m u)).trans hkz).trans (put_keeps 0 o z), ?_⟩
  have t0 : xreg 0 t = o := put_same 0 o z
  have t1 : xreg 1 t = m := (put_other (q := 1) (by decide) o z).trans z1
  simp only [Width.read, Width.bits, t0, t1]
  change [⟨.i64,o⟩,⟨.i8,m.setWidth 8⟩] = results b s
  dsimp only [m,o]
  cases b <;> rfl

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (code source.cc ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (code a.cc ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, b, hb, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_select_multi {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) ((code a.source.cc).length + 1) s
    Clif.runLoop env p (fuel + 3) cs = .returned [Width.w64.read 0 final, Width.w8.read 1 final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, he⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (linesOk a.source.cc) (fun e => codeSteps e s a.source.cc)
    (good := fun t => [Width.w64.read 0 t, Width.w8.read 1 t] = results (predicate a.source.cc s) s)
    (fun _ h => by rw [Width.read_pc, Width.read_pc]; exact h)
  rw [he]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128SelectMulti
