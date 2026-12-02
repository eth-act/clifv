import FV.E2E.NativeReceiptReturn

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- Check the outgoing operands of a direct jump or split edge against the
original block call. The final alias map applies to uses, not block definitions. -/
def nativeEdgePinsB (ctx : Ctx) (resolve : Reg → Reg) (call : Clif.BlockCall)
    (target : Clif.Block) (edge dest : VBlock) : Bool :=
  decide (call.block = target.id) && decide (call.args.length = target.params.length) &&
    decide (dest.params.toList = target.params.map (fun (x, ty) => Reg.vreg x (tyClass ty))) &&
    match call.args.mapM ctx.valueReg? with
    | some src => decide (edge.branchArgs.toList = src.map resolve)
    | none => false

theorem nativeEdgePinsB_sound {ctx : Ctx} {g : Reg → Reg} {call : Clif.BlockCall}
    {target : Clif.Block} {edge dest : VBlock}
    (h : nativeEdgePinsB ctx g call target edge dest = true) :
    call.block = target.id ∧ call.args.length = target.params.length ∧
      dest.params.toList = target.params.map (fun (x, ty) => Reg.vreg x (tyClass ty)) ∧
      ∃ src, call.args.mapM ctx.valueReg? = some src ∧ edge.branchArgs.toList = src.map g := by
  simp only [nativeEdgePinsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, hl⟩, hd⟩, hs⟩ := h
  refine ⟨ht, hl, hd, ?_⟩
  split at hs
  · rename_i src hr
    exact ⟨src, hr, of_decide_eq_true hs⟩
  · cases hs
private theorem nativeEdge_argNums {ctx : Ctx} {a : Array (Option Nat)} {fuel : Nat}
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c) :
    ∀ {ids : List Nat} {src : List Reg}, ids.mapM ctx.valueReg? = some src →
      (src.map (lowerFunction.resolve a fuel)).mapM vregNum =
        .ok (ids.map (nativeResolvedNum a fuel)) := by
  intro ids
  induction ids with
  | nil =>
    intro src h
    cases h
    rfl
  | cons x xs ih =>
    intro src h
    simp only [List.mapM_cons] at h
    cases hx : ctx.valueReg? x with
    | none => simp [hx, bind, Option.bind] at h
    | some r =>
      cases ht : xs.mapM ctx.valueReg? with
      | none => simp [hx, ht, bind, Option.bind] at h
      | some rs =>
        simp [hx, ht, bind, Option.bind, pure] at h
        subst src
        obtain ⟨c, rfl⟩ := hreg x r hx
        simp [List.mapM_cons, nativeResolve_vreg, vregNum, ih ht, bind, Except.bind, pure, Except.pure]

private theorem nativeEdge_paramNums (ps : List (Nat × Clif.Ty)) :
    (ps.map (fun (x, ty) => Reg.vreg x (tyClass ty))).mapM vregNum = .ok (ps.map Prod.fst) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, ty⟩ := p
    simp [List.mapM_cons, vregNum, ih, bind, Except.bind, pure, Except.pure]

/-- The checked edge copies the full source virtual values into the
original destination parameters in parallel. -/
theorem nativeEdge_env {V : Type} {ctx : Ctx} {vc : VCode}
    {a : Array (Option Nat)} {fuel : Nat} {call : Clif.BlockCall}
    {target : Clif.Block} {edge dest : VBlock} {bi ti : Nat}
    (he : vc.blocks[bi]? = some edge) (hd : vc.blocks[ti]? = some dest)
    (hc : nativeEdgePinsB ctx (lowerFunction.resolve a fuel) call target edge dest = true)
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c) (ρ : Nat → V) :
    edgeEnv vc bi ti ρ = some
      (parCopyEnv ρ (target.params.map Prod.fst) (call.args.map (nativeResolvedNum a fuel))) := by
  obtain ⟨_, hl, hdp, src, hs, hba⟩ := nativeEdgePinsB_sound hc
  have hlen := mapM_option_length _ hs
  unfold edgeEnv
  have hp := nativeEdge_paramNums target.params
  rw [List.mapM_map] at hp
  simp [he, hd, ← Array.length_toList, hdp, hba, hl, hlen,
    nativeEdge_argNums hreg hs, hp, Except.toOption]

/-- Execute the edge jump using the certified parallel copy. -/
theorem nativeEdge_step {V W : Type} {sem : ISem V W} {ctx : Ctx} {vc : VCode}
    {a : Array (Option Nat)} {fuel : Nat} {call : Clif.BlockCall}
    {target : Clif.Block} {edge dest : VBlock} {bi ti k : Nat} {label : Label}
    (he : vc.blocks[bi]? = some edge) (hd : vc.blocks[ti]? = some dest)
    (hc : nativeEdgePinsB ctx (lowerFunction.resolve a fuel) call target edge dest = true)
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c)
    (hi : edge.insts[k]? = some (.jump label)) (hl : k + 1 = edge.insts.size)
    (hs : succOf vc bi 0 = some ti) (ρ : Nat → V) (w : W)
    (hsem : sem (.jump label) [] w = some ([], w, .goto 0)) :
    VStep vc sem (.run ⟨bi, k, ρ, w⟩)
      (.run ⟨ti, 0, parCopyEnv ρ (target.params.map Prod.fst)
        (call.args.map (nativeResolvedNum a fuel)), w⟩) := by
  exact VStep.step (ops := #[]) he hi rfl hsem rfl
    (.goto hl hs (nativeEdge_env he hd hc hreg ρ))

/-- Validate a direct jump against the actual VCode successor and edge pins. -/
def nativeJumpB (f : Clif.Function) (ctx : Ctx) (vc : VCode) (resolve : Reg → Reg)
    (bi ti : Nat) : Bool :=
  match f.blocks[bi]?, f.blocks[ti]?, vc.blocks[bi]?, vc.blocks[ti]? with
  | some b, some t, some vb, some vt =>
    match b.term, vb.insts[vb.insts.size - 1]? with
    | .jump call, some (.jump _) =>
      decide (succOf vc bi 0 = some ti) && nativeEdgePinsB ctx resolve call t vb vt
    | _, _ => false
  | _, _, _, _ => false

theorem nativeJumpB_sound {f : Clif.Function} {ctx : Ctx} {vc : VCode}
    {g : Reg → Reg} {bi ti : Nat} {b t : Clif.Block} {vb vt : VBlock} {call : Clif.BlockCall}
    (hb : f.blocks[bi]? = some b) (ht : f.blocks[ti]? = some t) (hs : b.term = .jump call)
    (hv : vc.blocks[bi]? = some vb) (hvt : vc.blocks[ti]? = some vt)
    (h : nativeJumpB f ctx vc g bi ti = true) :
    succOf vc bi 0 = some ti ∧ nativeEdgePinsB ctx g call t vb vt = true ∧
      ∃ label, vb.insts[vb.insts.size - 1]? = some (.jump label) := by
  simp only [nativeJumpB, hb, ht, hv, hvt, hs] at h
  split at h
  · rename_i call' label hcall he
    cases hcall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2, label, he⟩
  · contradiction

/-- Execute the certified direct jump from the end of its finalized block. -/
theorem nativeJump_step {V W : Type} {sem : ISem V W} {f : Clif.Function} {ctx : Ctx}
    {vc : VCode} {a : Array (Option Nat)} {fuel : Nat} {bi ti : Nat}
    {b t : Clif.Block} {vb vt : VBlock} {call : Clif.BlockCall}
    (hb : f.blocks[bi]? = some b) (ht : f.blocks[ti]? = some t) (hs : b.term = .jump call)
    (hv : vc.blocks[bi]? = some vb) (hvt : vc.blocks[ti]? = some vt)
    (h : nativeJumpB f ctx vc (lowerFunction.resolve a fuel) bi ti = true)
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c)
    (ρ : Nat → V) (w : W)
    (hsem : ∀ label, sem (.jump label) [] w = some ([], w, .goto 0)) :
    VStep vc sem (.run ⟨bi, vb.insts.size - 1, ρ, w⟩)
      (.run ⟨ti, 0, parCopyEnv ρ (t.params.map Prod.fst)
        (call.args.map (nativeResolvedNum a fuel)), w⟩) := by
  obtain ⟨hsucc, hp, label, hi⟩ := nativeJumpB_sound hb ht hs hv hvt h
  have hk := (getElem?_eq_some_iff.mp hi).1
  exact nativeEdge_step hv hvt hp hreg hi (by omega) hsucc ρ w (hsem label)

/-- A source block entry agrees with the VCode parallel copy when no alias
captures a destination parameter. -/
theorem nativeEdge_enterHeld {fr fr' : Clif.Frame} {call : Clif.BlockCall}
    {t : Clif.Block} {gn : Nat → Nat} {ρ : Nat → CV}
    (he : Clif.enterBlock fr call = .ok fr')
    (ht : fr.func.block? call.block = some t)
    (hnd : (t.params.map Prod.fst).Nodup)
    (halias : ∀ x p, p ∈ t.params.map Prod.fst → gn x = p → x = p)
    (hparam : ∀ p ∈ t.params.map Prod.fst, gn p = p)
    (hh : ValsHeld fr (ρ ∘ gn)) :
    ValsHeld fr' ((parCopyEnv ρ (t.params.map Prod.fst) (call.args.map gn)) ∘ gn) := by
  obtain ⟨target, args, regs, hb, ha, _, hset, rfl⟩ := Driver.enterBlock_spec he
  rw [ht] at hb
  cases hb
  have ⟨hlen, hget⟩ := Driver.getMany_spec ha
  intro x v hx
  by_cases hm : x ∈ t.params.map Prod.fst
  · obtain ⟨m, v', hp, hv, hreg⟩ := Driver.setMany_mem hset hnd x hm
    change regs x = some v at hx
    rw [hreg] at hx
    cases hx
    have hl : (t.params.map Prod.fst).length = call.args.length := by
      simpa only [List.length_map] using (Driver.setMany_length hset).trans hlen.symm
    have hi : m < call.args.length := hl ▸ (getElem?_eq_some_iff.mp hp).1
    have harg : call.args[m]? = some call.args[m] := by simp
    obtain ⟨w, hw, hvw⟩ := hget m _ harg
    rw [hv] at hvw
    cases hvw
    change VHolds v (parCopyEnv ρ (t.params.map Prod.fst) (call.args.map gn) (gn x))
    rw [hparam x hm, Driver.parCopyEnv_param hnd (by simpa using hl) m hp
      (by simp [List.getElem?_map, harg] : (call.args.map gn)[m]? = some (gn call.args[m]))]
    exact hh _ _ hw
  · have hsafe : gn x ∉ t.params.map Prod.fst := fun h => hm (halias x (gn x) h rfl ▸ h)
    change VHolds v (parCopyEnv ρ (t.params.map Prod.fst) (call.args.map gn) (gn x))
    rw [Driver.parCopyEnv_other hsafe]
    exact hh _ _ ((Driver.setMany_other hset hm).symm.trans hx)

/-- A sufficient alias guard for the full-frame edge invariant. Only entries
in the alias array can resolve to a different number. -/
def nativeEdgeAliasesB (a : Array (Option Nat)) (fuel : Nat) (t : Clif.Block) : Bool :=
  let ps := t.params.map Prod.fst
  let gn := nativeResolvedNum a fuel
  decide ps.Nodup && ps.all (fun p => decide (gn p = p)) &&
    (List.range a.size).all (fun x => let p := gn x; p == x || !ps.contains p)

theorem nativeEdgeAliasesB_sound {a : Array (Option Nat)} {fuel : Nat} {t : Clif.Block}
    (h : nativeEdgeAliasesB a fuel t = true) :
    let ps := t.params.map Prod.fst
    let gn := nativeResolvedNum a fuel
    ps.Nodup ∧ (∀ x p, p ∈ ps → gn x = p → x = p) ∧ (∀ p ∈ ps, gn p = p) := by
  simp only [nativeEdgeAliasesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, h.1.2⟩
  intro x p hp he
  by_cases hx : x < a.size
  · have hf := h.2 x (List.mem_range.mpr hx)
    rw [he] at hf
    have hpx : p = x := by simpa [List.contains_iff_mem, hp] using hf
    exact hpx.symm
  · have hn : a[x]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt hx)
    have hi : nativeResolvedNum a fuel x = x := by
      cases fuel <;> simp [nativeResolvedNum, lowerFunction.resolve, hn]
    exact hi.symm.trans he

/-- A checked direct jump reproduces a successful source block entry. -/
theorem nativeJump_enter {W : Type} {sem : ISem CV W} {f : Clif.Function} {ctx : Ctx}
    {vc : VCode} {a : Array (Option Nat)} {fuel : Nat} {bi ti : Nat}
    {b t : Clif.Block} {vb vt : VBlock} {call : Clif.BlockCall}
    {env : Clif.Env} {p : Clif.Program} {s s' : Clif.State}
    (hb : f.blocks[bi]? = some b) (ht : f.blocks[ti]? = some t) (hs : b.term = .jump call)
    (hv : vc.blocks[bi]? = some vb) (hvt : vc.blocks[ti]? = some vt)
    (h : nativeJumpB f ctx vc (lowerFunction.resolve a fuel) bi ti = true)
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c)
    (hbody : s.frame.body = []) (hterm : s.frame.term = .jump call)
    (hstep : Clif.step env p s = .next s') (htgt : s.frame.func.block? call.block = some t)
    (ha : nativeEdgeAliasesB a fuel t = true)
    (ρ : Nat → CV) (w : W)
    (hsem : ∀ label, sem (.jump label) [] w = some ([], w, .goto 0)) :
    let gn := nativeResolvedNum a fuel
    ValsHeld s.frame (ρ ∘ gn) →
    ∃ ρ', VStep vc sem (.run ⟨bi, vb.insts.size - 1, ρ, w⟩) (.run ⟨ti, 0, ρ', w⟩) ∧
      ValsHeld s'.frame (ρ' ∘ gn) ∧ s'.mem = s.mem ∧ s'.frame.slots = s.frame.slots := by
  intro gn hh
  obtain ⟨hnd, halias, hp⟩ := nativeEdgeAliasesB_sound ha
  simp only [Clif.step, hbody, hterm, Clif.stepTerm] at hstep
  cases he : Clif.enterBlock s.frame call with
  | trap code => simp [he, Clif.StepResult.ofRes] at hstep
  | stuck msg => simp [he, Clif.StepResult.ofRes] at hstep
  | ok fr' =>
    simp only [he, Clif.StepResult.ofRes_ok, Clif.StepResult.next.injEq] at hstep
    subst s'
    obtain ⟨_, _, _, _, _, _, _, hframe⟩ := Driver.enterBlock_spec he
    exact ⟨_, nativeJump_step hb ht hs hv hvt h hreg ρ w hsem,
      nativeEdge_enterHeld he htgt hnd halias hp hh, rfl, by simp [hframe]⟩

/-- A conditional branch's split edge must be a parameterless jump block.
The first hop carries no values; the second performs the source parallel copy. -/
def nativeSplitEdgeB (ctx : Ctx) (vc : VCode) (g : Reg → Reg) (call : Clif.BlockCall)
    (target : Clif.Block) (bi arm ei ti : Nat) : Bool :=
  match vc.blocks[bi]?, vc.blocks[ei]?, vc.blocks[ti]? with
  | some src, some edge, some dest =>
    match edge.insts[0]? with
    | some (MInst.jump _) =>
      decide (succOf vc bi arm = some ei) && decide (succOf vc ei 0 = some ti) &&
        decide (src.branchArgs = #[]) && decide (edge.params = #[]) &&
        decide (edge.insts.size = 1) && nativeEdgePinsB ctx g call target edge dest
    | _ => false
  | _, _, _ => false

theorem nativeSplitEdge_sound {V W : Type} {sem : ISem V W} {ctx : Ctx} {vc : VCode}
    {a : Array (Option Nat)} {fuel : Nat} {call : Clif.BlockCall} {target : Clif.Block}
    {bi arm ei ti : Nat} {src edge dest : VBlock}
    (hb : vc.blocks[bi]? = some src) (he : vc.blocks[ei]? = some edge)
    (hd : vc.blocks[ti]? = some dest)
    (hc : nativeSplitEdgeB ctx vc (lowerFunction.resolve a fuel) call target bi arm ei ti = true)
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c)
    (ρ : Nat → V) (w : W)
    (hsem : ∀ label, sem (.jump label) [] w = some ([], w, .goto 0)) :
    succOf vc bi arm = some ei ∧ edgeEnv vc bi ei ρ = some ρ ∧
      VStep vc sem (.run ⟨ei, 0, ρ, w⟩)
        (.run ⟨ti, 0, parCopyEnv ρ (target.params.map Prod.fst)
          (call.args.map (nativeResolvedNum a fuel)), w⟩) := by
  simp only [nativeSplitEdgeB, hb, he, hd] at hc
  split at hc
  · rename_i label hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hs, ht⟩, hargs⟩, hparams⟩, hlen⟩, hp⟩ := hc
    refine ⟨hs, ?_, nativeEdge_step he hd hp hreg hj (by simpa using hlen.symm)
      ht ρ w (hsem label)⟩
    simp [edgeEnv, hb, he, hargs, hparams, parCopyEnv, Except.toOption]
    rfl
  · contradiction

/-- Once the branch operation selects the CLIF arm, the two checked VCode
hops reproduce that source block entry. -/
theorem nativeBrif_split_step {W : Type} {sem : ISem CV W} {ctx : Ctx} {vc : VCode}
    {a : Array (Option Nat)} {fuel : Nat} {target : Clif.Block}
    {bi ei ti k : Nat} {src edge dest : VBlock}
    {yes no : Clif.BlockCall} {cond : Nat} {v : Clif.Val}
    {env : Clif.Env} {p : Clif.Program} {s s' : Clif.State}
    {mi : MInst} {ops : Array Operand} {uses : List CV} {ρ : Nat → CV} {w w' : W}
    (hb : vc.blocks[bi]? = some src) (he : vc.blocks[ei]? = some edge)
    (hd : vc.blocks[ti]? = some dest)
    (hbody : s.frame.body = []) (hterm : s.frame.term = .brif cond yes no)
    (hcond : s.frame.get cond = .ok v) (hstep : Clif.step env p s = .next s')
    (hi : src.insts[k]? = some mi) (hl : k + 1 = src.insts.size)
    (hops : mi.operands = .ok ops) (hu : (ops.toList.filter Operand.isUse).map (ρ ·.vreg) = uses)
    (hm : sem mi uses w = some ([], w', .goto (if Clif.Sem.truthy v.bits then 0 else 1)))
    (hdefs : ops.toList.filter Operand.isDef = [])
    (hjump : ∀ label, sem (.jump label) [] w' = some ([], w', .goto 0))
    (hc : nativeSplitEdgeB ctx vc (lowerFunction.resolve a fuel)
      (if Clif.Sem.truthy v.bits then yes else no) target bi
      (if Clif.Sem.truthy v.bits then 0 else 1) ei ti = true)
    (htgt : s.frame.func.block? (if Clif.Sem.truthy v.bits then yes else no).block = some target)
    (ha : nativeEdgeAliasesB a fuel target = true)
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c)
    (hh : ValsHeld s.frame (ρ ∘ nativeResolvedNum a fuel)) :
    ∃ ρ', Star (VStep vc sem) (.run ⟨bi, k, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld s'.frame (ρ' ∘ nativeResolvedNum a fuel) ∧
      s'.mem = s.mem ∧ s'.frame.slots = s.frame.slots := by
  obtain ⟨hnd, halias, hp⟩ := nativeEdgeAliasesB_sound ha
  obtain ⟨hs, henv, htail⟩ := nativeSplitEdge_sound hb he hd hc hreg ρ w' hjump
  have hhead : VStep vc sem (.run ⟨bi, k, ρ, w⟩) (.run ⟨ei, 0, ρ, w'⟩) :=
    VStep.step hb hi hops (hu.symm ▸ hm) (by simp [hdefs])
      (.goto hl hs (by simpa [hdefs, writeV] using henv))
  simp only [Clif.step, hbody, hterm, Clif.stepTerm, hcond, Clif.StepResult.ofRes_ok] at hstep
  cases hent : Clif.enterBlock s.frame (if Clif.Sem.truthy v.bits then yes else no) with
  | trap code => simp [hent, Clif.StepResult.ofRes] at hstep
  | stuck msg => simp [hent, Clif.StepResult.ofRes] at hstep
  | ok fr' =>
    simp only [hent, Clif.StepResult.ofRes_ok, Clif.StepResult.next.injEq] at hstep
    subst s'
    obtain ⟨_, _, _, _, _, _, _, hframe⟩ := Driver.enterBlock_spec hent
    exact ⟨_, (Star.single hhead).trans (Star.single htail),
      nativeEdge_enterHeld hent htgt hnd halias hp hh, rfl, by simp [hframe]⟩

/-- CBNZ tests the width of the source i32 or i64 condition. -/
theorem nativeBrif_notZero {v : Clif.Val} {a : CV} {sz : OperandSize}
    (hwidth : (v.ty = .i32 ∧ sz = .size32) ∨ (v.ty = .i64 ∧ sz = .size64))
    (hheld : VHolds v a) (r : Reg) (w : Arm.ArmState) :
    condBrHolds (.notZero r sz) [a] w = Clif.Sem.truthy v.bits := by
  obtain ⟨ty, bits⟩ := v
  rcases hwidth with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;>
    change ty = _ at ht <;> subst ty <;>
    simp only [VHolds] at hheld <;> subst hheld <;>
    simp [condBrHolds, lo64, Clif.Sem.truthy, OperandSize.is64, Clif.Ty.width, BitVec.setWidth_setWidth]
    <;> rfl

/-- Check the actual terminal instruction, including the resolved source
register and operand width. Its successor labels are checked separately. -/
def nativeBrifTestB (g : Reg → Reg) (cond : Nat) (ty : Clif.Ty) (vb : VBlock) : Bool :=
  match ty, vb.insts[vb.insts.size - 1]? with
  | .i32, some (.condBr _ _ (.notZero r .size32))
  | .i64, some (.condBr _ _ (.notZero r .size64)) => decide (r = g (.vreg cond .int))
  | _, _ => false

theorem nativeBrifTestB_sound {a : Array (Option Nat)} {fuel cond : Nat} {v : Clif.Val}
    {vb : VBlock} (h : nativeBrifTestB (lowerFunction.resolve a fuel) cond v.ty vb = true)
    (ρ : Nat → CV) (w : Arm.ArmState) (hh : VHolds v (ρ (nativeResolvedNum a fuel cond))) :
    ∃ yes no sz, let r := .vreg (nativeResolvedNum a fuel cond) .int
      vb.insts[vb.insts.size - 1]? = some (.condBr yes no (.notZero r sz)) ∧
      condBrHolds (.notZero r sz) [ρ (nativeResolvedNum a fuel cond)] w = Clif.Sem.truthy v.bits := by
  unfold nativeBrifTestB at h
  split at h
  · rename_i yes no r hty hi
    have hr := of_decide_eq_true h
    rw [nativeResolve_vreg] at hr
    subst r
    exact ⟨yes, no, .size32, hi, nativeBrif_notZero (.inl ⟨hty, rfl⟩) hh _ w⟩
  · rename_i yes no r hty hi
    have hr := of_decide_eq_true h
    rw [nativeResolve_vreg] at hr
    subst r
    exact ⟨yes, no, .size64, hi, nativeBrif_notZero (.inr ⟨hty, rfl⟩) hh _ w⟩
  · contradiction

/-- Refine a checked CBNZ and its split edge without an arm-selection premise. -/
theorem nativeBrif_checked_split {F : BitVec 64 → Prop} {sem : Sem} {ctx : Ctx} {vc : VCode}
    {a : Array (Option Nat)} {fuel : Nat} {target : Clif.Block}
    {bi ei ti : Nat} {src edge dest : VBlock} {yes no : Clif.BlockCall} {cond : Nat} {v : Clif.Val}
    {env : Clif.Env} {p : Clif.Program} {s s' : Clif.State} {ρ : Nat → CV} {w : Arm.ArmState}
    (href : Refines F sem) (hdriver : Driver.DriverSemG sem)
    (hb : vc.blocks[bi]? = some src) (he : vc.blocks[ei]? = some edge)
    (hd : vc.blocks[ti]? = some dest)
    (hbody : s.frame.body = []) (hterm : s.frame.term = .brif cond yes no)
    (hcond : s.frame.get cond = .ok v) (hstep : Clif.step env p s = .next s')
    (hcheck : nativeBrifTestB (lowerFunction.resolve a fuel) cond v.ty src = true)
    (hc : nativeSplitEdgeB ctx vc (lowerFunction.resolve a fuel)
      (if Clif.Sem.truthy v.bits then yes else no) target bi
      (if Clif.Sem.truthy v.bits then 0 else 1) ei ti = true)
    (htgt : s.frame.func.block? (if Clif.Sem.truthy v.bits then yes else no).block = some target)
    (ha : nativeEdgeAliasesB a fuel target = true)
    (hreg : ∀ x r, ctx.valueReg? x = some r → ∃ c, r = .vreg x c)
    (hh : ValsHeld s.frame (ρ ∘ nativeResolvedNum a fuel)) :
    ∃ ρ' w', Star (VStep vc sem) (.run ⟨bi, src.insts.size - 1, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld s'.frame (ρ' ∘ nativeResolvedNum a fuel) ∧
      s'.mem = s.mem ∧ s'.frame.slots = s.frame.slots ∧ SameWorld F w' w := by
  have hr : s.frame.regs cond = some v := by
    simp only [Clif.Frame.get] at hcond
    cases h : s.frame.regs cond <;> simp_all [Clif.Res.ofOption]
  obtain ⟨y, n, sz, hi, htruth⟩ := nativeBrifTestB_sound hcheck ρ w (hh cond v hr)
  let x := nativeResolvedNum a fuel cond
  let mi := MInst.condBr y n (.notZero (.vreg x .int) sz)
  have hs : ispec mi [ρ x] w = some ([], w, .goto (if Clif.Sem.truthy v.bits then 0 else 1)) := by
    change some ([], w, Ctl.goto (if condBrHolds (.notZero (.vreg x .int) sz) [ρ x] w then 0 else 1)) = _
    rw [htruth]
  obtain ⟨w', hm, hw⟩ := href mi [ρ x] w [] w hs
  have hk := (getElem?_eq_some_iff.mp hi).1
  obtain ⟨ρ', hv, hheld, hmem, hslots⟩ := nativeBrif_split_step
    (ops := #[⟨x, .int, .use, .early, .reg⟩]) hb he hd hbody hterm hcond hstep
    hi (by omega) rfl rfl hm rfl (fun l => hdriver.jump l w') hc htgt ha hreg hh
  exact ⟨ρ', w', hv, hheld, hmem, hslots, hw⟩

/-- Check an unsplit conditional arm. The actual successor receives an empty
parallel copy, so only branches without arguments can take this route. -/
def nativeDirectArmB (ctx : Ctx) (vc : VCode) (g : Reg → Reg) (call : Clif.BlockCall)
    (target : Clif.Block) (bi arm ti : Nat) : Bool :=
  match vc.blocks[bi]?, vc.blocks[ti]? with
  | some src, some dest =>
    call.args.isEmpty && decide (succOf vc bi arm = some ti) &&
      nativeEdgePinsB ctx g call target src dest
  | _, _ => false

theorem nativeDirectArm_sound {V : Type} {ctx : Ctx} {vc : VCode}
    {a : Array (Option Nat)} {fuel : Nat} {call : Clif.BlockCall} {target : Clif.Block}
    {bi arm ti : Nat} {src dest : VBlock} (hb : vc.blocks[bi]? = some src)
    (hd : vc.blocks[ti]? = some dest)
    (h : nativeDirectArmB ctx vc (lowerFunction.resolve a fuel) call target bi arm ti = true)
    (ρ : Nat → V) :
    succOf vc bi arm = some ti ∧ call.args = [] ∧ target.params = [] ∧
      edgeEnv vc bi ti ρ = some ρ := by
  simp only [nativeDirectArmB, hb, hd, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨hargs, hs⟩, hp⟩ := h
  have hps : target.params = [] := by
    have hl := (nativeEdgePinsB_sound hp).2.1
    simpa [hargs] using hl.symm
  obtain ⟨_, _, hdps, regs, hregs, hba⟩ := nativeEdgePinsB_sound hp
  have hnil : regs = [] := by simpa [hargs] using hregs.symm
  have hdnil : dest.params = #[] := by simpa [hps] using hdps
  have hbnil : src.branchArgs = #[] := by simpa [hnil] using hba
  refine ⟨hs, hargs, hps, ?_⟩
  simp [edgeEnv, hb, hd, hdnil, hbnil, Except.toOption]
  rfl

/-- Execute an unsplit CBNZ arm and match the CLIF transition. No parallel
copy is needed, so the held vector values are unchanged. -/
theorem nativeBrif_checked_direct {F : BitVec 64 → Prop} {sem : Sem} {ctx : Ctx} {vc : VCode}
    {a : Array (Option Nat)} {fuel : Nat} {target : Clif.Block}
    {bi ti : Nat} {src dest : VBlock} {yes no : Clif.BlockCall} {cond : Nat} {v : Clif.Val}
    {env : Clif.Env} {p : Clif.Program} {s s' : Clif.State} {ρ : Nat → CV} {w : Arm.ArmState}
    (href : Refines F sem) (hb : vc.blocks[bi]? = some src) (hd : vc.blocks[ti]? = some dest)
    (hbody : s.frame.body = []) (hterm : s.frame.term = .brif cond yes no)
    (hcond : s.frame.get cond = .ok v) (hstep : Clif.step env p s = .next s')
    (hcheck : nativeBrifTestB (lowerFunction.resolve a fuel) cond v.ty src = true)
    (hc : nativeDirectArmB ctx vc (lowerFunction.resolve a fuel)
      (if Clif.Sem.truthy v.bits then yes else no) target bi
      (if Clif.Sem.truthy v.bits then 0 else 1) ti = true)
    (htgt : s.frame.func.block? (if Clif.Sem.truthy v.bits then yes else no).block = some target)
    (hh : ValsHeld s.frame (ρ ∘ nativeResolvedNum a fuel)) :
    ∃ w', VStep vc sem (.run ⟨bi, src.insts.size - 1, ρ, w⟩) (.run ⟨ti, 0, ρ, w'⟩) ∧
      ValsHeld s'.frame (ρ ∘ nativeResolvedNum a fuel) ∧
      s'.mem = s.mem ∧ s'.frame.slots = s.frame.slots ∧ SameWorld F w' w := by
  have hr : s.frame.regs cond = some v := by
    simp only [Clif.Frame.get] at hcond
    cases h : s.frame.regs cond <;> simp_all [Clif.Res.ofOption]
  obtain ⟨y, n, sz, hi, htruth⟩ := nativeBrifTestB_sound hcheck ρ w (hh cond v hr)
  let x := nativeResolvedNum a fuel cond
  let mi := MInst.condBr y n (.notZero (.vreg x .int) sz)
  have hs : ispec mi [ρ x] w = some ([], w, .goto (if Clif.Sem.truthy v.bits then 0 else 1)) := by
    change some ([], w, Ctl.goto (if condBrHolds (.notZero (.vreg x .int) sz) [ρ x] w then 0 else 1)) = _
    rw [htruth]
  obtain ⟨w', hm, hw⟩ := href mi [ρ x] w [] w hs
  obtain ⟨hsucc, hargs, hps, henv⟩ := nativeDirectArm_sound hb hd hc ρ
  have hk := (getElem?_eq_some_iff.mp hi).1
  have hv : VStep vc sem (.run ⟨bi, src.insts.size - 1, ρ, w⟩) (.run ⟨ti, 0, ρ, w'⟩) :=
    VStep.step (ops := #[⟨x, .int, .use, .early, .reg⟩]) hb hi rfl hm rfl
      (.goto (by omega) hsucc henv)
  simp only [Clif.step, hbody, hterm, Clif.stepTerm, hcond, Clif.StepResult.ofRes_ok] at hstep
  cases hent : Clif.enterBlock s.frame (if Clif.Sem.truthy v.bits then yes else no) with
  | trap code => simp [hent, Clif.StepResult.ofRes] at hstep
  | stuck msg => simp [hent, Clif.StepResult.ofRes] at hstep
  | ok fr' =>
    simp only [hent, Clif.StepResult.ofRes_ok, Clif.StepResult.next.injEq] at hstep
    subst s'
    have held := nativeEdge_enterHeld (gn := nativeResolvedNum a fuel) hent htgt
      (by simp [hps]) (by simp [hps]) (by simp [hps]) hh
    obtain ⟨_, _, _, _, _, _, _, hframe⟩ := Driver.enterBlock_spec hent
    have hcopy : parCopyEnv ρ [] [] = ρ := rfl
    exact ⟨w', hv, by simpa [hps, hargs, hcopy] using held, rfl, by simp [hframe], hw⟩

end E2E
