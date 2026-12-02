import FV.E2E.NativeReceiptReturn
import FV.E2E.NativeReceiptSim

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

/-- The call selected by the source terminator, even if two targets have
identical frame contents. -/
def NativeSourceEdge (fr : Clif.Frame) (call : Clif.BlockCall) : Prop :=
  fr.term = .jump call ∨
    ∃ cond yes no v, fr.term = .brif cond yes no ∧ fr.get cond = .ok v ∧
      call = (if Clif.Sem.truthy v.bits then yes else no)

theorem NativeSourceEdge.unique {fr : Clif.Frame} {a b : Clif.BlockCall}
    (ha : NativeSourceEdge fr a) (hb : NativeSourceEdge fr b) : a = b := by
  rcases ha with ha | ⟨c, y, n, v, ha, hv, rfl⟩ <;>
    rcases hb with hb | ⟨d, y', n', v', hb, hv', rfl⟩
  · exact Clif.Terminator.jump.inj (ha.symm.trans hb)
  · cases ha.symm.trans hb
  · cases ha.symm.trans hb
  · obtain ⟨rfl, rfl, rfl⟩ := Clif.Terminator.brif.inj (ha.symm.trans hb)
    cases Clif.Res.ok.inj (hv.symm.trans hv')
    rfl

/-- Recover the block entry represented by a successful source jump or
conditional step. Both forms preserve memory and the caller stack. -/
theorem nativeEdge_source {env : Clif.Env} {p : Clif.Program} {s t : Clif.State}
    {call : Clif.BlockCall} (hb : s.frame.body = [])
    (ht : NativeSourceEdge s.frame call)
    (hs : Clif.step env p s = .next t) :
    Clif.enterBlock s.frame call = .ok t.frame ∧ t.callers = s.callers ∧ t.mem = s.mem := by
  have heq : Clif.step env p s =
      Clif.StepResult.ofRes (Clif.enterBlock s.frame call) (fun fr => .next {s with frame := fr}) := by
    rcases ht with hj | ⟨cond, yes, no, v, hc, hv, rfl⟩
    · simp only [Clif.step, hb, hj, Clif.stepTerm]
    · simp only [Clif.step, hb, hc, Clif.stepTerm, hv, Clif.StepResult.ofRes_ok]
  rw [heq] at hs
  cases he : Clif.enterBlock s.frame call with
  | stuck msg => simp [he, Clif.StepResult.ofRes] at hs
  | trap code => simp [he, Clif.StepResult.ofRes] at hs
  | ok fr =>
    simp only [he, Clif.StepResult.ofRes_ok, Clif.StepResult.next.injEq] at hs
    subst t
    exact ⟨rfl, rfl, rfl⟩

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
  obtain ⟨he, _, hm⟩ := nativeEdge_source hbody (Or.inl hterm) hstep
  obtain ⟨_, _, _, _, _, _, _, hframe⟩ := Driver.enterBlock_spec he
  exact ⟨_, nativeJump_step hb ht hs hv hvt h hreg ρ w hsem,
    nativeEdge_enterHeld he htgt hnd halias hp hh, hm, by simp [hframe]⟩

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
  obtain ⟨hent, _, hmem⟩ := nativeEdge_source hbody
    (Or.inr ⟨cond, yes, no, v, hterm, hcond, rfl⟩) hstep
  obtain ⟨_, _, _, _, _, _, _, hframe⟩ := Driver.enterBlock_spec hent
  exact ⟨_, (Star.single hhead).trans (Star.single htail),
    nativeEdge_enterHeld hent htgt hnd halias hp hh, hmem, by simp [hframe]⟩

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
  obtain ⟨hent, _, hmem⟩ := nativeEdge_source hbody
    (Or.inr ⟨cond, yes, no, v, hterm, hcond, rfl⟩) hstep
  have held := nativeEdge_enterHeld (gn := nativeResolvedNum a fuel) hent htgt
    (by simp [hps]) (by simp [hps]) (by simp [hps]) hh
  obtain ⟨_, _, _, _, _, _, _, hframe⟩ := Driver.enterBlock_spec hent
  have hcopy : parCopyEnv ρ [] [] = ρ := rfl
  exact ⟨w', hv, by simpa [hps, hargs, hcopy] using held, hmem, by simp [hframe], hw⟩

/-- Follow a checked block's statements and its direct terminating jump. -/
theorem NativeCheckedBody.source_block_jump {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (bi ti start n entry : Nat) (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi)
    (hentry : 0 < n → (r 0).offset = entry)
    (hready : nativeBodyReadyB body = true)
    (htrace : ∀ j < n, NativeSourceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hinitBound : 0 < n → NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      (r 0).before.nextVreg (s 0).frame.regs)
    (hnextBound : ∀ j, j + 1 < n → nativeNextBoundB body (r j) (r (j + 1)) = true)
    {b t : Clif.Block} {vb vt : VBlock} {call : Clif.BlockCall} {s' : Clif.State}
    (hb : f.blocks[bi]? = some b) (ht : f.blocks[ti]? = some t) (hs : b.term = .jump call)
    (hv : body.vcode.blocks[bi]? = some vb) (hvt : body.vcode.blocks[ti]? = some vt)
    (hexit : (if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size) =
      vb.insts.size - 1)
    (hj : nativeJumpB f body.ctx body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi ti = true)
    (ha : nativeEdgeAliasesB body.state.alias (body.state.alias.size + 1) t = true)
    (hend : (s n).frame.body = []) (hterm : (s n).frame.term = .jump call)
    (hstep : Clif.step env p (s n) = .next s')
    (htgt : (s n).frame.func.block? call.block = some t)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base))
      (.run ⟨bi, entry, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld s'.frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR s'.frame.slots s'.mem w' := by
  obtain ⟨file, world, hp, hh, hm'⟩ :=
    body.source_prefix hbase hdsem hMR hctx hMRo bi start n entry s r hr hblock hentry
      hready htrace hinitBound hnextBound ρ w hheld hm
  rw [hexit] at hp
  have hreg : ∀ x v, body.ctx.valueReg? x = some v → ∃ c, v = .vreg x c :=
    fun x v hv => ⟨_, (nativeQCtxCheck_sound hctx).valueReg x v hv⟩
  obtain ⟨file', hvstep, hh', hmem, hslots⟩ := nativeJump_enter
    (sem := nativeQSem F Rd fn base) hb ht hs hv hvt hj hreg hend hterm hstep htgt ha
    file world (fun label => (nativeQSem_driver hdsem).jump label world) hh
  exact ⟨file', world, hp.trans (Star.single hvstep), hh', hslots ▸ hmem ▸ hm'⟩

/-- Classify the emitted successor as a direct arm or a checked split edge. -/
def nativeBrifArmB (ctx : Ctx) (vc : VCode) (a : Array (Option Nat)) (fuel : Nat)
    (call : Clif.BlockCall) (t : Clif.Block) (bi arm ti : Nat) : Bool :=
  let g := lowerFunction.resolve a fuel
  match succOf vc bi arm with
  | none => false
  | some ei =>
    if ei = ti then nativeDirectArmB ctx vc g call t bi arm ti
    else nativeSplitEdgeB ctx vc g call t bi arm ei ti && nativeEdgeAliasesB a fuel t

theorem nativeBrifArmB_sound {ctx : Ctx} {vc : VCode} {a : Array (Option Nat)} {fuel : Nat}
    {call : Clif.BlockCall} {t : Clif.Block} {bi arm ti : Nat}
    (h : nativeBrifArmB ctx vc a fuel call t bi arm ti = true) :
    let g := lowerFunction.resolve a fuel
    nativeDirectArmB ctx vc g call t bi arm ti = true ∨
      ∃ ei edge, vc.blocks[ei]? = some edge ∧ nativeSplitEdgeB ctx vc g call t bi arm ei ti = true ∧
        nativeEdgeAliasesB a fuel t = true := by
  unfold nativeBrifArmB at h
  split at h
  · contradiction
  · rename_i ei _
    split at h
    · exact Or.inl h
    · simp only [Bool.and_eq_true] at h
      cases he : vc.blocks[ei]? with
      | none => simp [nativeSplitEdgeB, he] at h
      | some edge => exact Or.inr ⟨ei, edge, he, h.1, h.2⟩

/-- Follow checked statements and a direct or split CBNZ into the selected successor. -/
theorem NativeCheckedBody.source_block_brif {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (bi ti start n entry : Nat) (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hblock : ∀ j < n, (r j).block = bi)
    (hentry : 0 < n → (r 0).offset = entry)
    (hready : nativeBodyReadyB body = true)
    (htrace : ∀ j < n, NativeSourceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hinitBound : 0 < n → NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      (r 0).before.nextVreg (s 0).frame.regs)
    (hnextBound : ∀ j, j + 1 < n → nativeNextBoundB body (r j) (r (j + 1)) = true)
    {t : Clif.Block} {vb vt : VBlock} {yes no : Clif.BlockCall} {cond : Nat}
    {v : Clif.Val} {s' : Clif.State}
    (hv : body.vcode.blocks[bi]? = some vb) (hvt : body.vcode.blocks[ti]? = some vt)
    (hexit : (if n = 0 then entry else (r (n - 1)).offset + (r (n - 1)).after.emitted.size) =
      vb.insts.size - 1)
    (hend : (s n).frame.body = []) (hterm : (s n).frame.term = .brif cond yes no)
    (hc : (s n).frame.get cond = .ok v) (hstep : Clif.step env p (s n) = .next s')
    (htgt : (s n).frame.func.block? (if Clif.Sem.truthy v.bits then yes else no).block = some t)
    (hcheck : nativeBrifTestB
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) cond v.ty vb = true)
    (hroute : nativeBrifArmB body.ctx body.vcode body.state.alias (body.state.alias.size + 1)
      (if Clif.Sem.truthy v.bits then yes else no) t bi
      (if Clif.Sem.truthy v.bits then 0 else 1) ti = true)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base))
      (.run ⟨bi, entry, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld s'.frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR s'.frame.slots s'.mem w' := by
  obtain ⟨file, world, hp, hh, hm'⟩ :=
    body.source_prefix hbase hdsem hMR hctx hMRo bi start n entry s r hr hblock hentry
      hready htrace hinitBound hnextBound ρ w hheld hm
  rw [hexit] at hp
  have href := (nativeQSem_refines (Rd := Rd) (ctx := fn) hbase).1
  rcases nativeBrifArmB_sound hroute with hd | ⟨ei, edge, he, hs, ha⟩
  · obtain ⟨w', hnext, hheld', hmem, hslots, hw⟩ :=
      nativeBrif_checked_direct href hv hvt hend hterm hc hstep hcheck hd htgt hh
    exact ⟨file, w', hp.trans (Star.single hnext), hheld',
      hMR _ _ _ _ hw.nf (hslots ▸ hmem ▸ hm')⟩
  · have hreg : ∀ x v, body.ctx.valueReg? x = some v → ∃ c, v = .vreg x c :=
      fun x v hv => ⟨_, (nativeQCtxCheck_sound hctx).valueReg x v hv⟩
    obtain ⟨file', w', hnext, hheld', hmem, hslots, hw⟩ :=
      nativeBrif_checked_split href (nativeQSem_driver hdsem).toDriverSemG
        hv he hvt hend hterm hc hstep hcheck hs htgt ha hreg hh
    exact ⟨file', w', hp.trans hnext, hheld', hMR _ _ _ _ hw.nf (hslots ▸ hmem ▸ hm')⟩

/-- Check a finalized conditional instruction and both successors without
running the source function. The value type comes from the lowering context. -/
def nativeBrifB {f : Clif.Function} (body : NativeCheckedBody f) (bi : Nat) : Bool :=
  match f.blocks[bi]?, body.vcode.blocks[bi]? with
  | some b, some vb =>
    match b.term with
    | .brif cond yes no =>
      let a := body.state.alias
      let fuel := a.size + 1
      let test := match body.ctx.valueType? cond with
        | some (.int 32) => nativeBrifTestB (lowerFunction.resolve a fuel) cond .i32 vb
        | some (.int 64) => nativeBrifTestB (lowerFunction.resolve a fuel) cond .i64 vb
        | _ => false
      let checkArm := fun (call : Clif.BlockCall) arm =>
        match Driver.blockIdx? f call.block with
        | some ti => (f.blocks[ti]?).any fun t =>
          nativeBrifArmB body.ctx body.vcode a fuel call t bi arm ti
        | none => false
      test && checkArm yes 0 && checkArm no 1
    | _ => false
  | _, _ => false

theorem nativeBrifB_sound {f : Clif.Function} {body : NativeCheckedBody f} {bi cond : Nat}
    {b : Clif.Block} {vb : VBlock} {yes no : Clif.BlockCall} {v : Clif.Val}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (ht : b.term = .brif cond yes no) (h : nativeBrifB body bi = true)
    (hty : body.ctx.valueType? cond = some (CTy.ofClif v.ty)) :
    let a := body.state.alias
    let fuel := a.size + 1
    let truth := Clif.Sem.truthy v.bits
    let call := if truth then yes else no
    nativeBrifTestB (lowerFunction.resolve a fuel) cond v.ty vb = true ∧
      ∃ ti t, Driver.blockIdx? f call.block = some ti ∧ f.blocks[ti]? = some t ∧
        nativeBrifArmB body.ctx body.vcode a fuel call t bi (if truth then 0 else 1) ti = true := by
  simp only [nativeBrifB, hb, hv, ht, Bool.and_eq_true] at h
  obtain ⟨⟨htest, hy⟩, hn⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hty] at htest
    cases v with
    | mk ty bits => cases ty <;> simp_all [CTy.ofClif]
  · cases hr : Clif.Sem.truthy v.bits
    · simp only [hr, Bool.false_eq_true, if_false]
      split at hn
      · rename_i ti hi
        cases hs : f.blocks[ti]? with
        | none => simp [hs] at hn
        | some t => exact ⟨ti, t, hi, hs, by simpa [hs] using hn⟩
      · contradiction
    · simp only [hr, if_true]
      split at hy
      · rename_i ti hi
        cases hs : f.blocks[ti]? with
        | none => simp [hs] at hy
        | some t => exact ⟨ti, t, hi, hs, by simpa [hs] using hy⟩
      · contradiction

/-- A statically checked conditional arm names an existing VCode destination. -/
theorem nativeBrifArmB_target {ctx : Ctx} {vc : VCode} {a : Array (Option Nat)} {fuel : Nat}
    {call : Clif.BlockCall} {t : Clif.Block} {bi arm ti : Nat}
    (h : nativeBrifArmB ctx vc a fuel call t bi arm ti = true) :
    ∃ vt, vc.blocks[ti]? = some vt := by
  cases he : vc.blocks[ti]? with
  | some vt => exact ⟨vt, rfl⟩
  | none =>
    rcases nativeBrifArmB_sound h with hd | ⟨ei, edge, hs, hc, ha⟩
    · simp [nativeDirectArmB, he] at hd
    · simp [nativeSplitEdgeB, he] at hc

private theorem nativeBlock_lookup {f : Clif.Function} {id ti : Nat} {t : Clif.Block}
    (hidx : Driver.blockIdx? f id = some ti) (htgt : f.blocks[ti]? = some t) :
    f.block? id = some t := by
  obtain ⟨hl, hp, hlt⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  have heq : f.blocks[ti] = t := Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans htgt)
  unfold Clif.Function.block?
  rw [List.find?_eq_some_iff_getElem]
  exact ⟨heq ▸ hp, ti, hl, heq, fun j hj => by simpa using hlt j hj⟩

/-- A static conditional check supplies the exact final instruction and
target for a source frame whose condition has the checked context type. -/
theorem nativeBrifB_frame {f : Clif.Function} {body : NativeCheckedBody f} {bi cond : Nat}
    {b : Clif.Block} {vb : VBlock} {yes no : Clif.BlockCall} {v : Clif.Val} {fr : Clif.Frame}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (ht : b.term = .brif cond yes no) (h : nativeBrifB body bi = true)
    (hty : body.ctx.valueType? cond = some (CTy.ofClif v.ty)) (hf : fr.func = f) :
    let a := body.state.alias
    let fuel := a.size + 1
    let truth := Clif.Sem.truthy v.bits
    let call := if truth then yes else no
    nativeBrifTestB (lowerFunction.resolve a fuel) cond v.ty vb = true ∧
      ∃ ti t vt, Driver.blockIdx? f call.block = some ti ∧
        fr.func.block? call.block = some t ∧ body.vcode.blocks[ti]? = some vt ∧
        nativeBrifArmB body.ctx body.vcode a fuel call t bi (if truth then 0 else 1) ti = true := by
  obtain ⟨hcheck, ti, t, hidx, htgt, harm⟩ := nativeBrifB_sound hb hv ht h hty
  obtain ⟨vt, hvt⟩ := nativeBrifArmB_target harm
  exact ⟨hcheck, ti, t, vt, hidx, hf ▸ nativeBlock_lookup hidx htgt, hvt, harm⟩

/-- From a static branch receipt and typed source trace, refine the complete
block without a separate premise selecting the destination or edge shape. -/
theorem NativeCheckedBody.checked_block_brif {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (bi start n entry : Nat) (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hready : nativeBodyReadyB body = true)
    (htrace : ∀ j < n, NativeSourceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hinitBound : 0 < n → NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      (r 0).before.nextVreg (s 0).frame.regs)
    (hbounds : nativeBodyBoundsB body = true)
    {b : Clif.Block} {vb : VBlock} {yes no : Clif.BlockCall} {cond : Nat}
    {v : Clif.Val} {s' : Clif.State}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hn : n = b.body.length) (hlayout : nativeBlockLayoutB body bi start entry = true)
    (hstatic : nativeBrifB body bi = true) (ht : b.term = .brif cond yes no)
    (hf0 : (s 0).frame.func = f) (hlen : (s 0).frame.body.length = n)
    (ht0 : (s 0).frame.term = b.term)
    (hc : (s n).frame.get cond = .ok v) (hty : body.ctx.valueType? cond = some (CTy.ofClif v.ty))
    (hstep : Clif.step env p (s n) = .next s')
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    ∃ ti ρ' w', Driver.blockIdx? f (if Clif.Sem.truthy v.bits then yes else no).block = some ti ∧
      Star (VStep body.vcode (nativeQSem F Rd fn base))
      (.run ⟨bi, entry, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld s'.frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR s'.frame.slots s'.mem w' := by
  subst n
  obtain ⟨hblock, hentry, hexit⟩ := nativeBlockLayoutB_offsets hb hv hlayout hr
  obtain ⟨hend, hf, hterm⟩ := nativeTrace_term hready hr htrace hlen
  obtain ⟨hcheck, ti, t, vt, hidx, htgt, hvt, hroute⟩ :=
    nativeBrifB_frame hb hv ht hstatic hty (hf.trans hf0)
  obtain ⟨ρ', w', hs, hh, hw⟩ :=
    body.source_block_brif hbase hdsem hMR hctx hMRo bi ti start b.body.length entry s r hr hblock hentry
      hready htrace hinitBound (nativeBodyBoundsB_sequence hbounds hr hblock)
      hv hvt hexit hend (hterm.trans (ht0.trans ht)) hc hstep
      htgt hcheck hroute ρ w hheld hm
  exact ⟨ti, ρ', w', hidx, hs, hh, hw⟩

/-- Certify a jump without a caller-supplied target index. -/
def nativeJumpBlockB {f : Clif.Function} (body : NativeCheckedBody f) (bi : Nat) : Bool :=
  match f.blocks[bi]? with
  | some b =>
    match b.term with
    | .jump call =>
      match Driver.blockIdx? f call.block with
      | some ti => (f.blocks[ti]?).any fun t =>
        let a := body.state.alias
        nativeJumpB f body.ctx body.vcode (lowerFunction.resolve a (a.size + 1)) bi ti &&
          nativeEdgeAliasesB a (a.size + 1) t
      | none => false
    | _ => false
  | none => false

theorem nativeJumpBlockB_sound {f : Clif.Function} {body : NativeCheckedBody f} {bi : Nat}
    {b : Clif.Block} {call : Clif.BlockCall}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .jump call)
    (h : nativeJumpBlockB body bi = true) :
    let a := body.state.alias
    ∃ ti t vt, Driver.blockIdx? f call.block = some ti ∧ f.blocks[ti]? = some t ∧
      body.vcode.blocks[ti]? = some vt ∧
      nativeJumpB f body.ctx body.vcode (lowerFunction.resolve a (a.size + 1)) bi ti = true ∧
      nativeEdgeAliasesB a (a.size + 1) t = true := by
  simp only [nativeJumpBlockB, hb, ht] at h
  split at h
  · rename_i ti hi
    cases hs : f.blocks[ti]? with
    | none => simp [hs] at h
    | some t =>
      simp only [hs, Option.any, Bool.and_eq_true] at h
      cases hv : body.vcode.blocks[ti]? with
      | none =>
        have hc := h.1
        simp [nativeJumpB, hb, hs, hv] at hc
      | some vt => exact ⟨ti, t, vt, hi, hs, hv, h.1, h.2⟩
  · contradiction

/-- The currently proved native terminator families. This is a receipt
check, not a production admission decision. -/
def nativeBlockTermB {f : Clif.Function} (body : NativeCheckedBody f) (bi : Nat) : Bool :=
  match f.blocks[bi]? with
  | some b =>
    match b.term with
    | .jump _ => nativeJumpBlockB body bi
    | .brif .. => nativeBrifB body bi
    | .ret _ => nativeReturnB f body.vcode
        (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi
    | _ => false
  | none => false

def nativeTermsB {f : Clif.Function} (body : NativeCheckedBody f) : Bool :=
  (List.range f.blocks.length).all (nativeBlockTermB body)

theorem nativeTermsB_sound {f : Clif.Function} {body : NativeCheckedBody f}
    (h : nativeTermsB body = true) {bi : Nat} {b : Clif.Block}
    (hb : f.blocks[bi]? = some b) :
    (match b.term with
    | .jump _ => nativeJumpBlockB body bi
    | .brif .. => nativeBrifB body bi
    | .ret _ => nativeReturnB f body.vcode
        (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi
    | _ => false) = true := by
  have hi := (List.getElem?_eq_some_iff.mp hb).1
  have ht := List.all_eq_true.mp h bi (List.mem_range.mpr hi)
  simpa only [nativeBlockTermB, hb] using ht

/-- A checked jump block reaches the successor selected by the source label. -/
theorem NativeCheckedBody.checked_block_jump {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    (bi start n entry : Nat) (s : Nat → Clif.State) (r : Nat → LowerStmtReceipt)
    (hr : ∀ j < n, body.state.receipts[start + j]? = some (r j))
    (hready : nativeBodyReadyB body = true) (hbounds : nativeBodyBoundsB body = true)
    (htrace : ∀ j < n, NativeSourceStep body Rd env p (start + j) bi (r j) (s j) (s (j + 1)))
    (hinitBound : 0 < n → NativeRegsBelow
      (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
      (r 0).before.nextVreg (s 0).frame.regs)
    {b : Clif.Block} {vb : VBlock} {call : Clif.BlockCall} {s' : Clif.State}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hn : n = b.body.length) (hlayout : nativeBlockLayoutB body bi start entry = true)
    (hstatic : nativeJumpBlockB body bi = true) (ht : b.term = .jump call)
    (hf0 : (s 0).frame.func = f) (hlen : (s 0).frame.body.length = n)
    (ht0 : (s 0).frame.term = b.term) (hstep : Clif.step env p (s n) = .next s')
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    ∃ ti ρ' w', Driver.blockIdx? f call.block = some ti ∧
      Star (VStep body.vcode (nativeQSem F Rd fn base))
        (.run ⟨bi, entry, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld s'.frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR s'.frame.slots s'.mem w' := by
  subst n
  obtain ⟨hblock, hentry, hexit⟩ := nativeBlockLayoutB_offsets hb hv hlayout hr
  obtain ⟨hend, hf, hterm⟩ := nativeTrace_term hready hr htrace hlen
  obtain ⟨ti, target, vt, hidx, htarget, hvt, hj, ha⟩ := nativeJumpBlockB_sound hb ht hstatic
  have htgt : (s b.body.length).frame.func.block? call.block = some target :=
    (hf.trans hf0) ▸ nativeBlock_lookup hidx htarget
  obtain ⟨ρ', w', hs, hh, hm'⟩ :=
    body.source_block_jump hbase hdsem hMR hctx hMRo bi ti start b.body.length entry s r hr hblock hentry
      hready htrace hinitBound (nativeBodyBoundsB_sequence hbounds hr hblock)
      hb htarget ht hv hvt hexit hj ha hend (hterm.trans (ht0.trans ht)) hstep htgt ρ w hheld hm
  exact ⟨ti, ρ', w', hidx, hs, hh, hm'⟩

/-- Check the fresh-register watermark for the values bound by a block edge. -/
def nativeEdgeBoundB (a : Array (Option Nat)) (fuel lo : Nat) (target : Clif.Block) : Bool :=
  target.params.all fun p => decide (nativeResolvedNum a fuel p.1 < lo)

/-- A checked edge supplies the next block's initial register bound when
the incoming values already lie below that block's watermark. -/
theorem nativeEdge_regsBelow {a : Array (Option Nat)} {fuel lo : Nat}
    {fr fr' : Clif.Frame} {call : Clif.BlockCall} {target : Clif.Block}
    (he : Clif.enterBlock fr call = .ok fr') (ht : fr.func.block? call.block = some target)
    (h : nativeEdgeBoundB a fuel lo target = true)
    (hin : NativeRegsBelow (nativeResolvedNum a fuel) lo fr.regs) :
    NativeRegsBelow (nativeResolvedNum a fuel) lo fr'.regs := by
  obtain ⟨b, args, regs, hblock, _, _, hset, rfl⟩ := Driver.enterBlock_spec he
  rw [ht] at hblock
  cases hblock
  exact hin.setMany (Nat.le_refl _) hset (by simpa [nativeEdgeBoundB, List.all_map] using h)

/-- Entering a checked successor establishes parameter types and keeps
inherited pure definitions valid if the edge does not replace their operands. -/
theorem nativeEdge_dfg {ctx : Ctx} {fr fr' : Clif.Frame} {call : Clif.BlockCall}
    {target : Clif.Block}
    (he : Clif.enterBlock fr call = .ok fr') (ht : fr.func.block? call.block = some target)
    (hnd : (target.params.map Prod.fst).Nodup) (hparams : nativeEntryDFGB ctx target = true)
    (hdfg : DFGCons ctx fr)
    (hstable : ∀ x d info cl v, x ∉ target.params.map Prod.fst → fr.regs x = some v →
      ctx.defInst? x = some d → ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∉ target.params.map Prod.fst) :
    DFGCons ctx fr' := by
  obtain ⟨b, args, regs, hblock, _, htypes, hset, rfl⟩ := Driver.enterBlock_spec he
  rw [ht] at hblock
  cases hblock
  refine ⟨?_, ?_⟩
  · intro x d info cl v hd hi hcl hp hv
    change regs x = some v at hv
    by_cases hx : x ∈ target.params.map Prod.fst
    · obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hx
      have hn := (nativeEntryDFGB_param hparams hq).2
      rw [hqx, hd] at hn
      cases hn
    · have hbefore := (Driver.setMany_other hset hx).symm.trans hv
      obtain ⟨vs, hval, hh⟩ := hdfg.1 x d info cl v hd hi hcl hp hbefore
      refine ⟨vs, fun cm => ?_, hh⟩
      rw [← hval cm]
      exact Driver.evalInst_congr (fr := fr)
        (fr' := { fr with regs, body := target.body, term := target.term }) rfl rfl cm cl
        (fun y hy => Driver.setMany_other hset (hstable x d info cl v hx hbefore hd hi hcl hp y hy))
  · intro x ty v hty hv
    change regs x = some v at hv
    by_cases hx : x ∈ target.params.map Prod.fst
    · obtain ⟨q, hq, hqx, hvty⟩ := Driver.setMany_param_ty hset hnd htypes hx hv
      have hc := (nativeEntryDFGB_param hparams hq).1
      rw [hqx, hty] at hc
      exact (congrArg CTy.ofClif hvty).trans (Option.some.inj hc).symm
    · exact hdfg.2 x ty v hty ((Driver.setMany_other hset hx).symm.trans hv)

/-- Parallel edge copies preserve the registers live at the destination,
including parameters freshly bound by the original CLIF edge. -/
theorem nativeEdge_projectHeld {fr fr' : Clif.Frame} {call : Clif.BlockCall}
    {t : Clif.Block} {gn : Nat → Nat} {ρ : Nat → CV} {A B : List Clif.ValueId}
    (he : Clif.enterBlock fr call = .ok fr') (ht : fr.func.block? call.block = some t)
    (hnd : (t.params.map Prod.fst).Nodup)
    (hparam : ∀ p ∈ t.params.map Prod.fst, gn p = p)
    (hargs : ∀ x ∈ call.args, x ∈ A)
    (hkeep : ∀ x ∈ B, x ∉ t.params.map Prod.fst → x ∈ A ∧ gn x ∉ t.params.map Prod.fst)
    (hh : ValsHeld (Driver.restrict fr A) (ρ ∘ gn)) :
    ValsHeld (Driver.restrict fr' B) ((parCopyEnv ρ (t.params.map Prod.fst) (call.args.map gn)) ∘ gn) := by
  obtain ⟨target, args, regs, hb, ha, _, hset, rfl⟩ := Driver.enterBlock_spec he
  rw [ht] at hb
  cases hb
  have ⟨hlen, hget⟩ := Driver.getMany_spec ha
  intro x v hx
  have hxB : x ∈ B := Driver.restrict_regs_isSome (by rw [hx]; rfl)
  rw [Driver.restrict_regs_of_mem hxB] at hx
  change regs x = some v at hx
  change VHolds v (parCopyEnv ρ (t.params.map Prod.fst) (call.args.map gn) (gn x))
  by_cases hm : x ∈ t.params.map Prod.fst
  · obtain ⟨m, v', hp, hv, hreg⟩ := Driver.setMany_mem hset hnd x hm
    rw [hreg] at hx
    cases hx
    have hl : (t.params.map Prod.fst).length = call.args.length := by
      simpa only [List.length_map] using (Driver.setMany_length hset).trans hlen.symm
    have hi : m < call.args.length := hl ▸ (getElem?_eq_some_iff.mp hp).1
    have harg : call.args[m]? = some call.args[m] := by simp
    obtain ⟨w, hw, hvw⟩ := hget m _ harg
    rw [hv] at hvw
    cases hvw
    rw [hparam x hm, Driver.parCopyEnv_param hnd (by simpa using hl) m hp
      (by simp [List.getElem?_map, harg] : (call.args.map gn)[m]? = some (gn call.args[m]))]
    exact hh _ _ ((Driver.restrict_regs_of_mem (hargs _ (List.mem_iff_getElem?.mpr ⟨m, harg⟩))).trans hw)
  · obtain ⟨hxA, hsafe⟩ := hkeep x hxB hm
    rw [Driver.parCopyEnv_other hsafe]
    exact hh x v ((Driver.restrict_regs_of_mem hxA).trans ((Driver.setMany_other hset hm).symm.trans hx))

/-- A branch preserves the projected DFG: inherited values retain their
operands, and destination parameters have types but no instruction definition. -/
theorem nativeEdge_projectDFG {ctx : Ctx} {fr fr' : Clif.Frame} {call : Clif.BlockCall}
    {target : Clif.Block} {A B : List Clif.ValueId}
    (he : Clif.enterBlock fr call = .ok fr') (ht : fr.func.block? call.block = some target)
    (hnd : (target.params.map Prod.fst).Nodup) (hparams : nativeEntryDFGB ctx target = true)
    (hdfg : DFGCons ctx (Driver.restrict fr A))
    (hkeep : ∀ x ∈ B, x ∉ target.params.map Prod.fst → x ∈ A)
    (hstable : ∀ x ∈ B, x ∉ target.params.map Prod.fst → ∀ d info cl,
      ctx.defInst? x = some d → ctx.insts[d]? = some info → info.clif = some cl →
      pureInst cl = true → ∀ y ∈ Driver.instArgs cl, y ∈ B ∧ y ∉ target.params.map Prod.fst) :
    DFGCons ctx (Driver.restrict fr' B) := by
  obtain ⟨b, args, regs, hb, _, htypes, hset, rfl⟩ := Driver.enterBlock_spec he
  rw [ht] at hb
  cases hb
  refine ⟨?_, ?_⟩
  · intro x d info cl v hd hi hc hp hv
    have hxB : x ∈ B := Driver.restrict_regs_isSome (by rw [hv]; rfl)
    rw [Driver.restrict_regs_of_mem hxB] at hv
    change regs x = some v at hv
    by_cases hx : x ∈ target.params.map Prod.fst
    · obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hx
      have hn := (nativeEntryDFGB_param hparams hq).2
      rw [hqx, hd] at hn
      cases hn
    · have hbefore := (Driver.restrict_regs_of_mem (fr := fr) (hkeep x hxB hx)).trans
        ((Driver.setMany_other hset hx).symm.trans hv)
      obtain ⟨vals, hev, hval⟩ := hdfg.1 x d info cl v hd hi hc hp hbefore
      refine ⟨vals, fun cm => ?_, hval⟩
      refine (Driver.evalInst_congr (fr := Driver.restrict fr A) ?_ ?_ cm cl ?_).trans (hev cm)
      · rfl
      · rfl
      · intro y hy
        obtain ⟨hyB, hyP⟩ := hstable x hxB hx d info cl hd hi hc hp y hy
        rw [Driver.restrict_regs_of_mem hyB, Driver.restrict_regs_of_mem (hkeep y hyB hyP)]
        exact Driver.setMany_other hset hyP
  · intro x ty v hty hv
    have hxB : x ∈ B := Driver.restrict_regs_isSome (by rw [hv]; rfl)
    rw [Driver.restrict_regs_of_mem hxB] at hv
    change regs x = some v at hv
    by_cases hx : x ∈ target.params.map Prod.fst
    · obtain ⟨q, hq, hqx, hvty⟩ := Driver.setMany_param_ty hset hnd htypes hx hv
      have hc := (nativeEntryDFGB_param hparams hq).1
      rw [hqx, hty] at hc
      exact (congrArg CTy.ofClif hvty).trans (Option.some.inj hc).symm
    · exact hdfg.2 x ty v hty ((Driver.restrict_regs_of_mem (hkeep x hxB hx)).trans
        ((Driver.setMany_other hset hx).symm.trans hv))

/-- A jump or conditional edge selected by the interpreter is unchanged by
register projection when the condition remains available. -/
theorem NativeSourceEdge.restrict {fr : Clif.Frame} {call : Clif.BlockCall} {A : List Clif.ValueId}
    (h : NativeSourceEdge fr call)
    (hcond : ∀ cond yes no, fr.term = .brif cond yes no → cond ∈ A) :
    NativeSourceEdge (Driver.restrict fr A) call := by
  rcases h with hj | ⟨cond, yes, no, v, ht, hv, hc⟩
  · exact Or.inl hj
  · exact Or.inr ⟨cond, yes, no, v, ht,
      (Driver.get_congr (Driver.restrict_regs_of_mem (hcond cond yes no ht))).trans hv, hc⟩

/-- Replay source block entry after projection. The edge reads the same
arguments and produces the same registers on the successor's available set. -/
theorem nativeEnterBlock_project {fr fr' : Clif.Frame} {call : Clif.BlockCall}
    {target : Clif.Block} {A B : List Clif.ValueId}
    (he : Clif.enterBlock fr call = .ok fr') (ht : fr.func.block? call.block = some target)
    (hnd : (target.params.map Prod.fst).Nodup) (hargs : ∀ x ∈ call.args, x ∈ A)
    (hkeep : ∀ x ∈ B, x ∈ A ∨ x ∈ target.params.map Prod.fst) :
    ∃ next, Clif.enterBlock (Driver.restrict fr A) call = .ok next ∧
      Driver.restrict next B = Driver.restrict fr' B := by
  obtain ⟨b, args, full, hb, ha, htys, hset, rfl⟩ := Driver.enterBlock_spec he
  rw [ht] at hb
  cases hb
  have ha' : (Driver.restrict fr A).getMany call.args = .ok args :=
    (Driver.getMany_congr (fun x hx => Driver.restrict_regs_of_mem (hargs x hx))).trans ha
  obtain ⟨tracked, hs⟩ := nativeSetMany_exists (Driver.restrict fr A).regs (Driver.setMany_length hset)
  refine ⟨{ fr with regs := tracked, body := target.body, term := target.term }, ?_, ?_⟩
  · change (do
      let b ← Clif.Res.ofOption s!"unknown block block{call.block}" (fr.func.block? call.block)
      let vs ← (Driver.restrict fr A).getMany call.args
      Clif.checkTys s!"arguments of block{call.block}" vs (b.params.map Prod.snd)
      let regs ← Clif.Res.ofOption "block arity" ((Driver.restrict fr A).regs.setMany (b.params.map Prod.fst) vs)
      pure { fr with regs, body := b.body, term := b.term }) = _
    simp [ht, ha', htys, hs, Clif.checkTys, Clif.Res.ofOption, Clif.Res.ok_bind, Clif.Res.pure_eq]
  · have hreg := nativeSetMany_restrict hset hs hnd hkeep
    cases fr
    simp only [Driver.restrict] at hreg ⊢
    rw [hreg]

/-- The selected original CLIF edge can be replayed on the available frame. -/
theorem nativeEdge_replay {env : Clif.Env} {p : Clif.Program} {s t : Clif.State}
    {call : Clif.BlockCall} {target : Clif.Block} {A B : List Clif.ValueId}
    (hb : s.frame.body = []) (hs : Clif.step env p s = .next t)
    (hsel : NativeSourceEdge s.frame call) (ht : s.frame.func.block? call.block = some target)
    (hnd : (target.params.map Prod.fst).Nodup)
    (hcond : ∀ cond yes no, s.frame.term = .brif cond yes no → cond ∈ A)
    (hargs : ∀ x ∈ call.args, x ∈ A)
    (hkeep : ∀ x ∈ B, x ∈ A ∨ x ∈ target.params.map Prod.fst) :
    ∃ next, Clif.step env p { s with frame := Driver.restrict s.frame A } =
        .next { t with frame := next } ∧ Driver.restrict next B = Driver.restrict t.frame B := by
  obtain ⟨he, hc, hm⟩ := nativeEdge_source hb hsel hs
  obtain ⟨next, hn, hr⟩ := nativeEnterBlock_project he ht hnd hargs hkeep
  refine ⟨next, ?_, hr⟩
  let u : Clif.State := { s with frame := Driver.restrict s.frame A }
  have hu : u.frame.body = [] := hb
  have hselected : NativeSourceEdge u.frame call := hsel.restrict hcond
  have heq : Clif.step env p u =
      Clif.StepResult.ofRes (Clif.enterBlock u.frame call) (fun fr => .next {u with frame := fr}) := by
    rcases hselected with hj | ⟨cond, yes, no, v, hterm, hv, rfl⟩
    · simp only [Clif.step, hu, hj, Clif.stepTerm]
    · simp only [Clif.step, hu, hterm, Clif.stepTerm, hv, Clif.StepResult.ofRes_ok]
  change Clif.step env p u = _
  rw [heq, show Clif.enterBlock u.frame call = .ok next from hn, Clif.StepResult.ofRes_ok]
  simp only [u, hc, hm]

/-- Simulate a successful source transfer using the static terminator receipt.
The destination and the conditional operand come from the source step, not
from an externally supplied machine trace. -/
theorem NativeCheckedBody.checked_term_next {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true)
    {bi : Nat} {b : Clif.Block} {vb : VBlock} {s t : Clif.State}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hstatic : nativeBlockTermB body bi = true)
    (hf : s.frame.func = f) (hempty : s.frame.body = []) (ht : s.frame.term = b.term)
    (hcall : s.callers = []) (hnext : Clif.step env p s = .next t)
    (hdfg : DFGCons body.ctx s.frame) (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld s.frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR s.frame.slots s.mem w) :
    ∃ ti ρ' w' call target, f.blocks[ti]? = some target ∧
      Driver.blockIdx? f call.block = some ti ∧ s.frame.func.block? call.block = some target ∧
      NativeSourceEdge s.frame call ∧ Clif.enterBlock s.frame call = .ok t.frame ∧ t.callers = [] ∧
      Star (VStep body.vcode (nativeQSem F Rd fn base))
        (.run ⟨bi, vb.insts.size - 1, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld t.frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR t.frame.slots t.mem w' := by
  have hreg : ∀ x v, body.ctx.valueReg? x = some v → ∃ c, v = .vreg x c :=
    fun x v hv => ⟨_, (nativeQCtxCheck_sound hctx).valueReg x v hv⟩
  let sem := nativeQSem F Rd fn base
  have hdriver : Driver.DriverSem sem := nativeQSem_driver hdsem
  have href : Refines F sem := (nativeQSem_refines hbase).1
  cases term : b.term with
  | jump call =>
    have hj : nativeJumpBlockB body bi = true := by simpa [nativeBlockTermB, hb, term] using hstatic
    obtain ⟨ti, target, vt, hidx, htarget, hvt, hcheck, ha⟩ := nativeJumpBlockB_sound hb term hj
    have htgt := hf ▸ nativeBlock_lookup hidx htarget
    have hterm := ht.trans term
    obtain ⟨hent, hcaller, _⟩ := nativeEdge_source hempty (Or.inl hterm) hnext
    obtain ⟨file, hsim, hh, hmem, hslots⟩ :=
      nativeJump_enter (sem := sem) hb htarget term hv hvt hcheck hreg hempty hterm hnext htgt
        ha ρ w (fun l => hdriver.jump l w) hheld
    exact ⟨ti, file, w, call, target, htarget, hidx, htgt, Or.inl hterm, hent, hcaller.trans hcall,
      Star.single hsim, hh, hslots ▸ hmem ▸ hm⟩
  | brif cond yes no =>
    have hbr : nativeBrifB body bi = true := by simpa [nativeBlockTermB, hb, term] using hstatic
    have hterm := ht.trans term
    cases hcond : s.frame.get cond with
    | trap c => simp [Clif.step, hempty, hterm, Clif.stepTerm, hcond, Clif.StepResult.ofRes] at hnext
    | stuck msg => simp [Clif.step, hempty, hterm, Clif.stepTerm, hcond, Clif.StepResult.ofRes] at hnext
    | ok v =>
      have hrv : s.frame.regs cond = some v := by
        simp only [Clif.Frame.get] at hcond
        cases hr : s.frame.regs cond <;> simp_all [Clif.Res.ofOption]
      have hty : body.ctx.valueType? cond = some (CTy.ofClif v.ty) := by
        cases hct : body.ctx.valueType? cond with
        | none => simp [nativeBrifB, hb, hv, term, hct] at hbr
        | some ty => exact congrArg some (hdfg.2 cond ty v hct hrv).symm
      obtain ⟨hcheck, ti, target, vt, hidx, htgt, hvt, harm⟩ :=
        nativeBrifB_frame hb hv term hbr hty hf
      let call := if Clif.Sem.truthy v.bits then yes else no
      have hselect : NativeSourceEdge s.frame call := Or.inr ⟨cond, yes, no, v, hterm, hcond, rfl⟩
      obtain ⟨hent, hcaller, _⟩ := nativeEdge_source hempty hselect hnext
      have htarget := Driver.blockIdx_block hidx (hf ▸ htgt)
      rcases nativeBrifArmB_sound harm with hd | ⟨ei, edge, he, hs, ha⟩
      · obtain ⟨world, hsim, hh, hmem, hslots, hw⟩ :=
          nativeBrif_checked_direct href hv hvt hempty hterm hcond hnext hcheck hd htgt hheld
        exact ⟨ti, ρ, world, call, target, htarget, hidx, htgt, hselect, hent, hcaller.trans hcall,
          Star.single hsim, hh, hMR _ _ _ _ hw.nf (hslots ▸ hmem ▸ hm)⟩
      · obtain ⟨file, world, hsim, hh, hmem, hslots, hw⟩ :=
          nativeBrif_checked_split href hdriver.toDriverSemG
            hv he hvt hempty hterm hcond hnext hcheck hs htgt ha hreg hheld
        exact ⟨ti, file, world, call, target, htarget, hidx, htgt, hselect, hent, hcaller.trans hcall,
          hsim, hh, hMR _ _ _ _ hw.nf (hslots ▸ hmem ▸ hm)⟩
  | ret xs =>
    have hs : Clif.stepTerm env p s (.ret xs) = .next t := by
      simpa only [Clif.step, hempty, ht, term] using hnext
    exact ((Driver.stepTerm_ret hcall).1 t hs).elim
  | _ => simp [nativeBlockTermB, hb, term] at hstatic

/-- Simulate the checked terminator on CFG-available values and carry the
relation to the original successor, not to a modified source program. -/
theorem NativeCheckedBody.projected_term_next {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true)
    {bi ti : Nat} {b target : Clif.Block} {vb : VBlock} {s t : Clif.State}
    {call : Clif.BlockCall} {A B : List Clif.ValueId}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hstatic : nativeBlockTermB body bi = true)
    (hf : s.frame.func = f) (hempty : s.frame.body = []) (ht : s.frame.term = b.term)
    (hcall : s.callers = []) (hnext : Clif.step env p s = .next t)
    (hsel : NativeSourceEdge s.frame call) (hidx : Driver.blockIdx? f call.block = some ti)
    (htarget : f.blocks[ti]? = some target) (hnd : (target.params.map Prod.fst).Nodup)
    (hcond : ∀ cond yes no, s.frame.term = .brif cond yes no → cond ∈ A)
    (hargs : ∀ x ∈ call.args, x ∈ A)
    (hkeep : ∀ x ∈ B, x ∈ A ∨ x ∈ target.params.map Prod.fst)
    (hdfg : DFGCons body.ctx (Driver.restrict s.frame A)) (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (Driver.restrict s.frame A)
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR s.frame.slots s.mem w) :
    ∃ ρ' w', Star (VStep body.vcode (nativeQSem F Rd fn base))
        (.run ⟨bi, vb.insts.size - 1, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld (Driver.restrict t.frame B)
        (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR t.frame.slots t.mem w' := by
  have htgt := hf ▸ nativeBlock_lookup hidx htarget
  obtain ⟨next, hstep, heq⟩ := nativeEdge_replay hempty hnext hsel htgt hnd hcond hargs hkeep
  obtain ⟨dest, file, world, edge, _, _, hi, _, hselected, _, _, hstar, hfile, hmem⟩ :=
    body.checked_term_next hbase hdsem hMR hctx (s := { s with frame := Driver.restrict s.frame A })
      hb hv hstatic hf hempty ht hcall hstep hdfg ρ w hheld hm
  have he := hselected.unique (hsel.restrict hcond)
  have hd := Option.some.inj (hi.symm.trans (he.symm ▸ hidx))
  subst dest
  have hslots := congrArg Clif.Frame.slots heq
  refine ⟨file, world, hstar, ?_, ?_⟩
  · rw [← heq]
    intro x v hx
    have hmem : x ∈ B := Driver.restrict_regs_isSome (fr := next) (by rw [hx]; rfl)
    rw [Driver.restrict_regs_of_mem hmem] at hx
    exact hfile x v hx
  · exact hslots ▸ hmem

/-- Compose a checked prefix and terminator into one source-driven block
transfer. The result is positioned at the original successor's entry. -/
theorem NativeCheckedBody.checked_next {F Rd : BitVec 64 → Prop}
    {fn : FnCtx} {base : Sem} {MR : MemRelT} {env : Clif.Env} {p : Clif.Program}
    {f : Clif.Function} {syms : String → Option Nat} (body : NativeCheckedBody f)
    (hbase : Refines F base) (hdsem : Driver.DriverSem base) (hMR : MRStable F MR)
    (hctx : nativeQCtxCheck f body.ctx = true) (hMRo : MemRelOk F fn.slotBase syms f MR)
    {bi entry : Nat} {b : Clif.Block} {vb : VBlock} {s : Nat → Clif.State} {t : Clif.State}
    (hb : f.blocks[bi]? = some b) (hv : body.vcode.blocks[bi]? = some vb)
    (hlayout : nativeBlockLayoutB body bi (nativeBlockStart f bi) entry = true)
    (hready : nativeBodyReadyB body = true) (hbounds : nativeBodyBoundsB body = true)
    (hbody : (s 0).frame.body = b.body) (hf : (s 0).frame.func = f) (ht : (s 0).frame.term = b.term)
    (hstep : ∀ j < b.body.length, Clif.step env p (s j) = .next (s (j + 1)))
    (htypes : nativeBodyDefsB body = true)
    (hdfg : DFGCons body.ctx (s 0).frame) (hssa : NativeBlockDFG body bi b.body.length s)
    (hread : ∀ j < b.body.length, (s j).mem.allocs = (s 0).mem.allocs → InitIn Rd (s j).mem)
    (hbound : 0 < b.body.length → ∀ r, body.state.receipts[nativeBlockStart f bi]? = some r →
      NativeRegsBelow (nativeResolvedNum body.state.alias (body.state.alias.size + 1))
        r.before.nextVreg (s 0).frame.regs)
    (hterm : nativeBlockTermB body bi = true) (hcall : (s b.body.length).callers = [])
    (hnext : Clif.step env p (s b.body.length) = .next t)
    (ρ : Nat → CV) (w : Arm.ArmState)
    (hheld : ValsHeld (s 0).frame
      (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)))
    (hm : MR (s 0).frame.slots (s 0).mem w) :
    ∃ ti ρ' w' call target, f.blocks[ti]? = some target ∧
      Driver.blockIdx? f call.block = some ti ∧ (s b.body.length).frame.func.block? call.block = some target ∧
      NativeSourceEdge (s b.body.length).frame call ∧
      Clif.enterBlock (s b.body.length).frame call = .ok t.frame ∧ t.callers = [] ∧
      t.frame.func = f ∧ t.frame.body = target.body ∧ t.frame.term = target.term ∧
      Star (VStep body.vcode (nativeQSem F Rd fn base)) (.run ⟨bi, entry, ρ, w⟩) (.run ⟨ti, 0, ρ', w'⟩) ∧
      ValsHeld t.frame (ρ' ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)) ∧
      MR t.frame.slots t.mem w' := by
  obtain ⟨file, world, hp, hh, hm', hempty, hfunc, hst, hcons⟩ :=
    body.checked_prefix hbase hdsem hMR hctx hMRo hb hv hlayout hready hbounds
      hbody hf ht hstep htypes hdfg hssa hread hbound ρ w hheld hm
  obtain ⟨ti, ρ', w', call, target, htarget, hidx, htgt, hselect, henter, hcall', hs, hh', hw⟩ :=
    body.checked_term_next hbase hdsem hMR hctx hb hv hterm hfunc hempty hst hcall hnext
      hcons file world hh hm'
  obtain ⟨dest, _, _, hdest, _, _, _, hfr⟩ := Driver.enterBlock_spec henter
  rw [htgt] at hdest
  cases hdest
  exact ⟨ti, ρ', w', call, target, htarget, hidx, htgt, hselect, henter, hcall',
    by simpa only [hfr] using hfunc, by simp [hfr], by simp [hfr], hp.trans hs, hh', hw⟩

end E2E
