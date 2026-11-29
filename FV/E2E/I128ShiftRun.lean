import FV.E2E.I128ShiftSource

namespace E2E.I128Shift

private def nextState (cs : Clif.State) (id : Nat) (v : Clif.Val) (rest : List Clif.Stmt) :
    Clif.State :=
  { cs with frame := { cs.frame with regs := cs.frame.regs.set id v, body := rest } }

private theorem step_linear (env : Clif.Env) (p : Clif.Program) (cs : Clif.State)
    {id : Nat} {i : Clif.Inst} {v : Clif.Val} {rest : List Clif.Stmt}
    (body : cs.frame.body = ⟨[id], i⟩ :: rest)
    (ev : Clif.evalInst cs.frame cs.mem i = .ok ([v], cs.mem)) :
    Clif.step env p cs = .next (nextState cs id v rest) := by
  have hc (fn args) : i ≠ .call fn args := by intro h; rw [h] at ev; cases ev
  have hi (sig callee args) : i ≠ .callIndirect sig callee args := by intro h; rw [h] at ev; cases ev
  rw [Clif.step_inst env p cs ⟨[id], i⟩ rest body hc hi, ev]
  rfl

private theorem eval_shift (op : SourceOp) {cs : Clif.State} {x y : Nat} {a b : Clif.Val}
    (ha : cs.frame.regs x = some a) (hb : cs.frame.regs y = some b) :
    Clif.evalInst cs.frame cs.mem (.binary op.clif a.ty x y) =
      .ok ([⟨a.ty, op.eval a.bits b.bits⟩], cs.mem) := by
  have hs : op.clif.isShift = true := by
    cases op with | shift op => cases op <;> rfl | rotate left => cases left <;> rfl
  simp [Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, ha, hb, Clif.Res.ofOption,
    Clif.Val.as?, hs, op.eval_clif, bind, Clif.Res.bind, pure]

private theorem eval_concat {cs : Clif.State} {x y : Nat} {lo hi : BitVec 64}
    (hx : cs.frame.regs x = some ⟨.i64, lo⟩) (hy : cs.frame.regs y = some ⟨.i64, hi⟩) :
    Clif.evalInst cs.frame cs.mem (.iconcat .i64 x y) = .ok ([pairVal hi lo], cs.mem) := by
  simp [Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, hx, hy, Clif.Res.ofOption, pairVal,
    Clif.Val.as?, Clif.Ty.double?, Clif.Sem.iconcat, bind, Clif.Res.bind, pure] <;> rfl

private theorem step_return (env : Clif.Env) (p : Clif.Program)
    {cs : Clif.State} {d : Nat} {v : Clif.Val} (hd : cs.frame.regs d = some v)
    (hb : cs.frame.body = []) (ht : cs.frame.term = .ret [d])
    (hrt : Clif.AbiParam.tys cs.frame.func.sig.returns = [v.ty])
    (hl : cs.frame.slots = []) (hc : cs.callers = []) :
    Clif.step env p cs = .done [v] cs.mem.leave := by
  simp [Clif.step, hb, ht, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get, hd,
    Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hrt, Clif.checkTys,
    hl, hc, Clif.Mem.free]
  exact congrArg Clif.Mem.leave (by cases cs.mem; simp)

private theorem run_shift (env : Clif.Env) (p : Clif.Program) (fuel : Nat) {cs : Clif.State}
    {op : SourceOp} {x y d : Nat} {a b : Clif.Val}
    (ha : cs.frame.regs x = some a) (hb : cs.frame.regs y = some b)
    (body : cs.frame.body = [⟨[d], .binary op.clif a.ty x y⟩])
    (ret : cs.frame.term = .ret [d])
    (hrt : Clif.AbiParam.tys cs.frame.func.sig.returns = [a.ty])
    (hl : cs.frame.slots = []) (hc : cs.callers = []) :
    Clif.runLoop env p (fuel + 2) cs = .returned [⟨a.ty, op.eval a.bits b.bits⟩] cs.mem.leave := by
  rw [show fuel + 2 = (fuel + 1) + 1 by rfl, Clif.runLoop_succ,
    step_linear env p cs body (eval_shift op ha hb)]
  dsimp only
  let t := nextState cs d ⟨a.ty, op.eval a.bits b.bits⟩ []
  exact (Clif.runLoop_succ env p fuel t).trans
    (by rw [step_return env p (cs := t) (Clif.Regs.set_same ..) rfl ret hrt hl hc]; rfl)

/-- The original CLIF execution returns the profile's typed shift or rotate, including its exact
ABI amount construction. No legalization or target artifact is assumed. -/
theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f (a.form.arguments s) cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + a.block.body.length + 1) cs =
      .returned [a.form.result a.op s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [a.form.retTy] := by
    rw [entered.func, a.signature.2]; rfl
  have ht := hterm.trans a.ret
  have h := hbody.trans a.body
  rw [a.body]
  have hd := a.distinct
  cases he : a.form with
  | wide w =>
    rw [he] at h hr
    have hd' : [a.lhs, a.rhs, a.dst].Nodup := by simpa [he, Form.ids] using hd
    have neq : a.lhs ≠ a.rhs := fun eq => (List.nodup_cons.mp hd').1 (by simp [eq])
    let v := pairVal (xreg 1 s) (xreg 0 s)
    let n := gprVal w.ty 2 s
    have r : cs.frame.regs = (Clif.Regs.empty.set a.lhs v).set a.rhs n :=
      (Option.some.inj (by simpa [he, Form.params, Form.arguments, Clif.Regs.setMany] using hregs)).symm
    exact run_shift env p fuel (x := a.lhs) (y := a.rhs) (d := a.dst) (a := v) (b := n)
      (by simp [r, Clif.Regs.set, neq]) (by simp [r, Clif.Regs.set]) h ht hr hs entered.callers
  | wideSwapped w =>
    rw [he] at h hr
    have hd' : [a.lhs, a.rhs, a.dst].Nodup := by simpa [he, Form.ids] using hd
    have neq : a.rhs ≠ a.lhs := fun eq => (List.nodup_cons.mp hd').1 (by simp [eq])
    let v := pairVal (xreg 3 s) (xreg 2 s)
    let n := gprVal w.ty 0 s
    have r : cs.frame.regs = (Clif.Regs.empty.set a.rhs n).set a.lhs v :=
      (Option.some.inj (by simpa [he, Form.params, Form.arguments, Clif.Regs.setMany] using hregs)).symm
    exact run_shift env p fuel (x := a.lhs) (y := a.rhs) (d := a.dst) (a := v) (b := n)
      (by simp [r, Clif.Regs.set]) (by simp [r, Clif.Regs.set, neq]) h ht hr hs entered.callers
  | widePair =>
    rw [he] at h hr
    have hd' : [a.lhs, a.rhs, a.dst].Nodup := by simpa [he, Form.ids] using hd
    have neq : a.lhs ≠ a.rhs := fun eq => (List.nodup_cons.mp hd').1 (by simp [eq])
    let v := pairVal (xreg 1 s) (xreg 0 s)
    let n := pairVal (xreg 3 s) (xreg 2 s)
    have r : cs.frame.regs = (Clif.Regs.empty.set a.lhs v).set a.rhs n :=
      (Option.some.inj (by simpa [he, Form.params, Form.arguments, Clif.Regs.setMany] using hregs)).symm
    exact run_shift env p fuel (x := a.lhs) (y := a.rhs) (d := a.dst) (a := v) (b := n)
      (by simp [r, Clif.Regs.set, neq]) (by simp [r, Clif.Regs.set]) h ht hr hs entered.callers
  | narrow w =>
    rw [he] at h hr
    have hd' : [a.lhs, a.rhs, a.dst].Nodup := by simpa [he, Form.ids] using hd
    have neq : a.lhs ≠ a.rhs := fun eq => (List.nodup_cons.mp hd').1 (by simp [eq])
    let v := gprVal w.ty 0 s
    let n := pairVal (xreg 3 s) (xreg 2 s)
    have r : cs.frame.regs = (Clif.Regs.empty.set a.lhs v).set a.rhs n :=
      (Option.some.inj (by simpa [he, Form.params, Form.arguments, Clif.Regs.setMany] using hregs)).symm
    exact run_shift env p fuel (x := a.lhs) (y := a.rhs) (d := a.dst) (a := v) (b := n)
      (by simp [r, Clif.Regs.set, neq]) (by simp [r, Clif.Regs.set]) h ht hr hs entered.callers
  | wideDup ex amt =>
    rw [he] at h hr
    have hd' : [a.lhs, a.rhs, a.dst, ex, amt].Nodup := by simpa [he, Form.ids] using hd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hd'
    let v := pairVal (xreg 1 s) (xreg 0 s)
    let n := gprVal .i8 2 s
    let ext := ((xreg 2 s).setWidth 8).setWidth 64
    let u : Clif.Val := ⟨.i64, ext⟩
    have r : cs.frame.regs = (Clif.Regs.empty.set a.lhs v).set a.rhs n :=
      (Option.some.inj (by simpa [he, Form.params, Form.arguments, Clif.Regs.setMany] using hregs)).symm
    have ev : Clif.evalInst cs.frame cs.mem (.extend .uextend .i64 a.rhs) = .ok ([u], cs.mem) := by
      simp [Clif.evalInst, Clif.Frame.get, r, Clif.Regs.set, Clif.Res.ofOption, Clif.Res.check, n,
        gprVal, Clif.Ty.width, u, ext, Clif.Sem.uextend, bind, Clif.Res.bind, pure]
    have h' : cs.frame.body =
        [⟨[ex], .extend .uextend .i64 a.rhs⟩, ⟨[amt], .iconcat .i64 ex ex⟩,
          ⟨[a.dst], .binary a.op.clif .i128 a.lhs amt⟩] := h
    change Clif.runLoop env p (fuel + 4) cs = _
    rw [show fuel + 4 = (fuel + 3) + 1 by rfl, Clif.runLoop_succ, step_linear env p cs h' ev]
    dsimp only
    rw [show fuel + 3 = (fuel + 2) + 1 by rfl, Clif.runLoop_succ,
      step_linear env p _ rfl (eval_concat (Clif.Regs.set_same ..) (Clif.Regs.set_same ..))]
    exact run_shift env p fuel (x := a.lhs) (y := amt) (d := a.dst) (a := v) (b := pairVal ext ext)
      (by simp [nextState, r, Clif.Regs.set, hd'.1.1, hd'.1.2.2.1, hd'.1.2.2.2])
      (by simp [nextState, Clif.Regs.set]) rfl ht hr hs entered.callers
  | narrowConcat w hi amt =>
    rw [he] at h hr
    have hd' : [a.lhs, a.rhs, a.dst, hi, amt].Nodup := by simpa [he, Form.ids] using hd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hd'
    let v := gprVal w.ty 0 s
    have r : cs.frame.regs = ((Clif.Regs.empty.set a.lhs v).set a.rhs (gprVal .i64 1 s)).set hi
        (gprVal .i64 2 s) :=
      (Option.some.inj (by simpa [he, Form.params, Form.arguments, Clif.Regs.setMany] using hregs)).symm
    have ev := eval_concat (cs := cs) (x := a.rhs) (y := hi) (lo := xreg 1 s) (hi := xreg 2 s)
      (by simp [r, Clif.Regs.set, hd'.2.1.2.1, gprVal])
      (by simp [r, Clif.Regs.set, gprVal])
    have h' : cs.frame.body =
        [⟨[amt], .iconcat .i64 a.rhs hi⟩, ⟨[a.dst], .binary a.op.clif w.ty a.lhs amt⟩] := h
    change Clif.runLoop env p (fuel + 3) cs = _
    rw [show fuel + 3 = (fuel + 2) + 1 by rfl, Clif.runLoop_succ, step_linear env p cs h' ev]
    exact run_shift env p fuel (x := a.lhs) (y := amt) (d := a.dst) (a := v)
      (b := pairVal (xreg 2 s) (xreg 1 s))
      (by simp [nextState, r, Clif.Regs.set, hd'.1.1, hd'.1.2.2.1, hd'.1.2.2.2])
      (by simp [nextState, Clif.Regs.set]) rfl ht hr hs entered.callers
  | narrowSext32 shifted =>
    rw [he] at h hr
    have hd' : [a.lhs, a.rhs, shifted, a.dst].Nodup := by simpa [he, Form.ids] using hd
    have neq : a.lhs ≠ a.rhs := fun eq => (List.nodup_cons.mp hd').1 (by simp [eq])
    let v := gprVal .i32 0 s
    let n := pairVal (xreg 3 s) (xreg 2 s)
    let bits := a.op.eval v.bits n.bits
    let z : Clif.Val := ⟨.i32, bits⟩
    let result : Clif.Val := ⟨.i64, Clif.Sem.sextend 64 bits⟩
    have r : cs.frame.regs = (Clif.Regs.empty.set a.lhs v).set a.rhs n :=
      (Option.some.inj (by simpa [he, Form.params, Form.arguments, Clif.Regs.setMany] using hregs)).symm
    let rest : List Clif.Stmt := [⟨[a.dst], .extend .sextend .i64 shifted⟩]
    let t := nextState cs shifted z rest
    have hshift : Clif.step env p cs = .next t :=
      step_linear env p cs h (eval_shift a.op (cs := cs) (x := a.lhs) (y := a.rhs) (a := v) (b := n)
        (by simp [r, Clif.Regs.set, neq]) (by simp [r, Clif.Regs.set]))
    have sext : Clif.evalInst t.frame t.mem (.extend .sextend .i64 shifted) = .ok ([result], t.mem) := by
      have reg : t.frame.regs shifted = some z := Clif.Regs.set_same ..
      simp [Clif.evalInst, Clif.Frame.get, reg, Clif.Res.ofOption, Clif.Res.check, z,
        Clif.Ty.width, result, bind, Clif.Res.bind, pure] <;> rfl
    let u := nextState t a.dst result []
    change Clif.runLoop env p (fuel + 3) cs = .returned [result] cs.mem.leave
    rw [show fuel + 3 = (fuel + 2) + 1 by rfl, Clif.runLoop_succ, hshift]
    dsimp only
    rw [show fuel + 2 = (fuel + 1) + 1 by rfl, Clif.runLoop_succ, step_linear env p t rfl sext]
    exact (Clif.runLoop_succ env p fuel u).trans
      (by rw [step_return env p (cs := u) (Clif.Regs.set_same ..) rfl ht hr hs entered.callers]; rfl)

end E2E.I128Shift
