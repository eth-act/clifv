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

end E2E
