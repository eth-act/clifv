import FV.Backend.Proof.ShapeS
import FV.Backend.Proof.DriverCheckCI

/-!
# The typed shape with `lowerFunction`'s try data (#419 slice 3)

`LowerShapeTCSI S`: `LowerShapeTCS S` (`ShapeS.lean`) whose `try_call` facts have
`lowerFunction`'s try data `tryCallDataL f ctx` (a `try_call_indirect` with `f32`/`f64`
arguments or returns gets the typed data `tryCallDataCI`) in place of `tryCallDataC`. Every
`LowerShapeTCS` is one (`LowerShapeTCS.toI`). The recorded lowering `lowTermCI`/`lowBlocksCI`
makes these calls (`lowTermCI_spec`, `lowBlocksCI_spec`). `LowerShapeTCS` is unchanged.
-/

namespace Backend.Proof.Driver

open Backend Backend.Proof

section
variable (S : InstScope) (f : Clif.Function) (vc : VCode) (ctx : Ctx) (st0 : LState)
  (R : Reg → Reg) (gn : Nat → Nat) (bl : List BLow)

/-- **`LowerShapeTCS` with `lowerFunction`'s try data** (#419 slice 3). -/
structure LowerShapeTCSI : Prop where
  hctx : ∃ ranges, buildCtx f = .ok (ctx, ranges, st0)
  ctxInvT : CtxInvT f ctx
  scope : S.P ctx
  ren : VRenaming R gn
  temps : ∀ n, st0.nextVreg ≤ n → gn n = n
  params : ∀ B ∈ f.blocks, ∀ p ∈ B.params, gn p.1 = p.1
  len : bl.length = f.blocks.length
  size : f.blocks.length ≤ vc.blocks.size
  valsBelow : ∀ x r, ctx.valueReg? x = some r → x < st0.nextVreg
  labels : ∀ l (vb : VBlock), vc.blocks[l]? = some vb → vb.label = l
  fresh : st0.nextVreg ≤ f.freshValue
  tslot : ∀ (bi : Nat) (B : Clif.Block) (L : BLow), f.blocks[bi]? = some B → bl[bi]? = some L →
    ctx.insts[L.start + B.body.length]? = some (⟨.op .unit, [], [], none⟩ : IInfo)
  blk : ∀ bi B L, f.blocks[bi]? = some B → bl[bi]? = some L →
    ∃ vb, vc.blocks[bi]? = some vb ∧
    L.sl.length = B.body.length ∧
    (∀ j stm sl, B.body[j]? = some stm → L.sl[j]? = some sl →
      (∃ info, ctx.insts[L.start + j]? = some info ∧ info.clif = some stm.inst ∧
        info.results = stm.results) ∧
      sl.st.emitted = #[] ∧ st0.nextVreg ≤ sl.st.nextVreg ∧
      (∃ tr, runTerm ctx "lower" [.inst (L.start + j)] sl.st = .ok (some (.regsVec sl.rss), sl.st', tr)) ∧
      (∀ (k : Nat) r out cls, stm.results[k]? = some r → sl.rss[k]? = some [.vreg out cls] →
        gn r = gn out)) ∧
    L.tst.emitted = #[] ∧ st0.nextVreg ≤ L.tst.nextVreg ∧
    (B.term.isTry = false → L.tl = none ∧ termData (abiTerm f B.term) = .ok L.data ∧
      ∃ out tr, runTerm (termCtx ctx (L.start + B.body.length) L.data)
        (termCall B.term (L.start + B.body.length) L.targets).1
        (termCall B.term (L.start + B.body.length) L.targets).2 L.tst = .ok (some out, L.tst', tr)) ∧
    (∀ et, IsTryWith B.term et → ∃ T, L.tl = some T ∧
      tryCallDataL f ctx B.term = .ok L.data ∧ exnTableOpndC f et = .ok (T.sig, T.items) ∧
      tryRegsOfC T.sig L.tst = some (T.regs, T.st1) ∧ tryInfoOf T.sig T.items L.targets = some T.info ∧
      ∃ out tr, runTerm (tryCtx ctx (L.start + B.body.length) L.data T.regs) "lower_branch"
        [.inst (L.start + B.body.length), .labels L.targets] { T.st1 with emitted := #[] } =
        .ok (some out, L.tst', tr)) ∧
    vb.insts.toList = preT f ctx R bi ++ ((List.range B.body.length).map (segT f ctx R bl bi)).flatten ++
      tseg R bl bi ∧
    tseg R bl bi ≠ [] ∧
    vb.params = (if bi = 0 then #[] else (B.params.map fun p => vregOf ctx p.1).toArray) ∧
    vb.branchArgs = (match B.term with
      | .jump bc => (bc.args.map fun a => R (vregOf ctx a)).toArray
      | _ => #[]) ∧
    (match B.term with
      | .jump bc => ∃ tl, blockIdx? f bc.block = some tl ∧ L.targets = [tl]
      | .tryCall _ _ et | .tryCallIndirect _ _ et => L.targets.length = et.dests.length ∧
        ∃ tl tlab T eb, blockIdx? f et.normal.block = some tl ∧ L.targets.getLast? = some tlab ∧
          L.tl = some T ∧ vc.blocks[tlab]? = some eb ∧ eb.insts = #[.jump tl] ∧ eb.params = #[] ∧
          eb.branchArgs = (et.normal.args.map (normArgRegT ctx R T.regs.1)).toArray ∧
          ∀ a ∈ et.normal.args, match a with
            | .val _ => True
            | .ret i => i < T.sig.returns.length
            | .exn _ => False
      | _ => L.targets.length = (dests B.term).length ∧
        ∀ (k : Nat) bc tlab, (dests B.term)[k]? = some bc → L.targets[k]? = some tlab →
          ∃ tl, blockIdx? f bc.block = some tl ∧
            (bc.args = [] → tlab = tl) ∧
            (bc.args ≠ [] → ∃ eb, vc.blocks[tlab]? = some eb ∧ eb.insts = #[.jump tl] ∧
              eb.params = #[] ∧ eb.branchArgs = (bc.args.map fun a => R (vregOf ctx a)).toArray))

end

/-- Every `LowerShapeTCS` is a `LowerShapeTCSI` (`tryCallDataL` extends `tryCallDataC`). -/
theorem LowerShapeTCS.toI {S : InstScope} {f : Clif.Function} {vc : VCode} {ctx : Ctx}
    {st0 : LState} {R : Reg → Reg} {gn : Nat → Nat} {bl : List BLow}
    (h : LowerShapeTCS S f vc ctx st0 R gn bl) : LowerShapeTCSI S f vc ctx st0 R gn bl := by
  refine ⟨h.hctx, h.ctxInvT, h.scope, h.ren, h.temps, h.params, h.len, h.size, h.valsBelow,
    h.labels, h.fresh, h.tslot, fun bi B L hB hL => ?_⟩
  obtain ⟨vb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h.blk bi B L hB hL
  refine ⟨vb, h1, h2, h3, h4, h5, h6, fun et ht => ?_, h8, h9, h10, h11, h12⟩
  obtain ⟨T, a1, a2, a3⟩ := h7 et ht
  exact ⟨T, a1, tryCallDataL_of_C a2, a3⟩

theorem lowTermCI_spec {f : Clif.Function} {ctx : Ctx} {tcall : TermCallF} {ycall : TryCallF}
    {ti : Nat} {t : Clif.Terminator} {tst : LState} {nl : Nat} {data : V} {targets : List Label}
    {tl : Option TryLow} {tst' : LState} {nl' : Nat}
    (h : lowTermCI f ctx tcall ycall ti t tst nl = some (data, targets, tl, tst', nl')) :
    (t.isTry = false → tl = none ∧ termData (abiTerm f t) = .ok data ∧
      ∃ out tr, tcall ti data t targets tst = .ok (some out, tst', tr)) ∧
    (∀ et, IsTryWith t et → ∃ T, tl = some T ∧ tryCallDataL f ctx t = .ok data ∧
      exnTableOpndC f et = .ok (T.sig, T.items) ∧ tryTargets f et.dests nl = some (targets, nl') ∧
      tryRegsOfC T.sig tst = some (T.regs, T.st1) ∧ tryInfoOf T.sig T.items targets = some T.info ∧
      ∃ out tr, ycall ti data T.regs targets { T.st1 with emitted := #[] } =
        .ok (some out, tst', tr)) := by
  cases t with
  | tryCall fn0 args0 et0 =>
    refine ⟨fun h' => by simp [Clif.Terminator.isTry] at h', fun et ht => ?_⟩
    obtain rfl : et = et0 := by
      rcases ht with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'; rfl
    simp only [lowTermCI] at h
    split at h
    · rename_i data0 sig items targets0 nl0 hd he htt
      split at h
      · rename_i trs st1 hr
        split at h
        · rename_i info hi
          split at h
          · rename_i o tst0 tr0 hy
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            exact ⟨⟨info, sig, items, trs, st1⟩, rfl, hd, he, htt, hr, hi, o, tr0, hy⟩
          · cases h
        · cases h
      · cases h
    · cases h
  | tryCallIndirect c args0 et0 =>
    refine ⟨fun h' => by simp [Clif.Terminator.isTry] at h', fun et ht => ?_⟩
    obtain rfl : et = et0 := by
      rcases ht with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'; rfl
    simp only [lowTermCI] at h
    split at h
    · rename_i data0 sig items targets0 nl0 hd he htt
      split at h
      · rename_i trs st1 hr
        split at h
        · rename_i info hi
          split at h
          · rename_i o tst0 tr0 hy
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            exact ⟨⟨info, sig, items, trs, st1⟩, rfl, hd, he, htt, hr, hi, o, tr0, hy⟩
          · cases h
        · cases h
      · cases h
    · cases h
  | _ =>
    refine ⟨fun _ => ?_, fun et ht => by rcases ht with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'⟩
    simp only [lowTermCI] at h
    split at h
    · rename_i data0 targets0 nl0 hd htg
      split at h
      · rename_i o tst0 tr0 hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hd, o, tr0, hy⟩
      · cases h
    · cases h

theorem lowBlocksCI_spec {f : Clif.Function} {ctx : Ctx} {call : StmtCall} {tcall : TermCallF}
    {ycall : TryCallF} :
    ∀ {Bs : List Clif.Block} {start : Nat} {st : LState} {nl : Nat} {bl : List BLow},
      lowBlocksCI f ctx call tcall ycall start Bs st nl = some bl →
      bl.length = Bs.length ∧
      ∀ (bi : Nat) (B : Clif.Block) (L : BLow), Bs[bi]? = some B → bl[bi]? = some L →
        L.sl.length = B.body.length ∧
        (∀ (j : Nat) (sl : SLow), L.sl[j]? = some sl →
          ∃ tr, call (L.start + j) sl.st = .ok (some (.regsVec sl.rss), sl.st', tr)) ∧
        L.tst.emitted = #[] ∧
        ∃ nl0 nl', lowTermCI f ctx tcall ycall (L.start + B.body.length) B.term L.tst nl0 =
          some (L.data, L.targets, L.tl, L.tst', nl') := by
  intro Bs
  induction Bs with
  | nil =>
    intro start st nl bl h
    simp only [lowBlocksCI, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun bi B L h => by simp at h⟩
  | cons B Bs ih =>
    intro start st nl bl h
    simp only [lowBlocksCI] at h
    cases hstm : lowStmts call start B.body st with
    | none => rw [hstm] at h; cases h
    | some q =>
      obtain ⟨sls, stE⟩ := q
      rw [hstm] at h
      simp only at h
      cases hterm : lowTermCI f ctx tcall ycall (start + B.body.length) B.term
          { stE with emitted := #[] } nl with
      | none => rw [hterm] at h; cases h
      | some q =>
        obtain ⟨data, targets, tl, tst', nl'⟩ := q
        rw [hterm] at h
        simp only at h
        cases hrec : lowBlocksCI f ctx call tcall ycall (start + B.body.length + 1) Bs
            { tst' with emitted := #[] } nl' with
        | none => rw [hrec] at h; cases h
        | some bl' =>
          rw [hrec] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hbl⟩ := ih hrec
          obtain ⟨hsl, hsj⟩ := lowStmts_spec hstm
          refine ⟨by simp [hlen], fun bi B' L hB hL => ?_⟩
          cases bi with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hB hL
            subst hB hL
            exact ⟨hsl, hsj, rfl, nl, nl', hterm⟩
          | succ bi =>
            simp only [List.getElem?_cons_succ] at hB hL
            exact hbl bi B' L hB hL

end Backend.Proof.Driver
