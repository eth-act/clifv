import FV.Backend.Proof.RegallocCover
import FV.E2E.GuardedVecMem
import FV.E2E.ExecReads
import FV.E2E.RegLevelOpNA
import FV.E2E.RegLevelCall

namespace Backend.Proof

set_option maxHeartbeats 4000000 in
/-- The checked assignment of a native 16-byte load emits executable
straight-line code, including any stack-offset materialization. -/
theorem linesOk_assignedQLoad {ctx : FnCtx} {am : AMode} {d : Nat} {fl : Clif.MemFlags}
    {regs : Array Reg} {i' : MInst} (hm : QMemAddr am)
    (hasg : (MInst.load .fpuLoad128 (.vreg d .float) am fl).assign regs = .ok i') :
    LinesOk ctx i' ∧ (∀ ds, i' ≠ .args ds) ∧ (∀ us, i' ≠ .rets us) := by
  cases hm <;> assign_inv hasg <;>
    exact ⟨linesOk_load _ _ _ _ _ (fun _ h => AMode.noConfusion h),
      fun _ h => MInst.noConfusion h, fun _ h => MInst.noConfusion h⟩

set_option maxHeartbeats 4000000 in
/-- The checked assignment of a native 16-byte store emits executable
straight-line code, including any stack-offset materialization. -/
theorem linesOk_assignedQStore {ctx : FnCtx} {am : AMode} {d : Nat} {fl : Clif.MemFlags}
    {regs : Array Reg} {i' : MInst} (hm : QMemAddr am)
    (hasg : (MInst.store .fpuStore128 (.vreg d .float) am fl).assign regs = .ok i') :
    LinesOk ctx i' ∧ (∀ ds, i' ≠ .args ds) ∧ (∀ us, i' ≠ .rets us) := by
  cases hm <;> assign_inv hasg <;>
    exact ⟨linesOk_store _ _ _ _ _ (fun _ h => AMode.noConfusion h),
      fun _ h => MInst.noConfusion h, fun _ h => MInst.noConfusion h⟩

/-- The guarded virtual address of every native Q load covers the reads
of its allocated line sequence. -/
theorem qLoad_reads {ctx : FnCtx} {F Rd : BitVec 64 → Prop} {d : Nat} {am : AMode}
    {fl : Clif.MemFlags} {ops : Array Operand} {regs : Array Reg}
    {i' : MInst} {s w : Arm.ArmState} {a : BitVec 64} {ps ps' : PState} {ls : List Line}
    (hops : (MInst.load .fpuLoad128 (.vreg d .float) am fl).operands = .ok ops)
    (hok : AllocOk ops regs)
    (hasg : (MInst.load .fpuLoad128 (.vreg d .float) am fl).assign regs = .ok i')
    (hw : SameWorld F s w)
    (ha : amodeAddr ctx.slotBase am 16 (useVals ops regs s) w = some a)
    (hr : ∀ k < 16, Rd (a + BitVec.ofNat 64 k))
    (hl : i'.lines ctx ps = .ok (ls, ps')) (env : Env) : LinesReads env ls s Rd := by
  have hsp : spOf s = spOf w := hw.1 (.GPR 31#5) (by simp [Masked])
  have hfp := hw.1 (.GPR 29#5) (by simp [Masked])
  have ext {e : ExtendOp} (he : e = .uxtw ∨ e = .sxtw) : extOk e := by
    rcases he with rfl | rfl <;> decide
  have finish {m : AMode} {r : Reg}
      (hm : MemMode LoadOp.fpuLoad128.bytes m)
      (haddr : m.addr ctx LoadOp.fpuLoad128.bytes s = a)
      (he : (MInst.load .fpuLoad128 r m fl).lines ctx ps = .ok (ls, ps')) :
      LinesReads env ls s Rd := by
    refine (mload_reads_all ctx hm he env s).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    simpa only [haddr] using hr k hk
  cases qMemAddr_of_amodeAddr ha <;> cases hops
  all_goals
    have hs := hok.size
    have hf := hok.fits
    first
    | (obtain ⟨rd, rfl⟩ := regs1 hs
       simp [RegFits, OpSpec.def_] at hf
       obtain ⟨D, rfl, _⟩ := hf)
    | (obtain ⟨rd, rn, rfl⟩ := regs2 hs
       simp [RegFits, OpSpec.def_, OpSpec.use] at hf
       obtain ⟨⟨D, rfl, _⟩, ⟨N, rfl, hN⟩⟩ := hf)
    | (obtain ⟨rd, rn, rm, rfl⟩ := regs3 hs
       simp [RegFits, OpSpec.def_, OpSpec.use] at hf
       obtain ⟨⟨D, rfl, _⟩, ⟨N, rfl, hN⟩, ⟨M, rfl, hM⟩⟩ := hf)
    cases hasg
    refine finish ?_ ?_ hl
    · first
      | trivial
      | exact mm_unscaled (by assumption) (by assumption) _ (by omega)
      | exact mm_uoff (by assumption) (by assumption) _ (by omega)
      | exact mm_regReg _ _ (by omega) (by omega)
      | exact mm_regScaled _ _ (by omega) (by omega)
      | exact mm_regExtended (ext (by assumption)) _ _ (by omega) (by omega)
      | exact mm_regScaledExtended (ext (by assumption)) _ _ (by omega) (by omega)
    · have hfp' : Arm.r (.GPR (rnum 29)) s = Arm.r (.GPR 29#5) w := hfp
      (try rcases ‹_ = ExtendOp.uxtw ∨ _ = ExtendOp.sxtw› with rfl | rfl) <;>
        simp (config := {decide := true}) [AMode.addr, regX, hsp, hfp', LoadOp.bytes, ExtendOp.bits,
          Arm.extend_reg, Arm.decode_reg_extend, Arm.ExtendType.unsigned_len, log2] <;>
        simp [amodeAddr, useVals, Operand.isUse, OpSpec.def_, OpSpec.use, regVal, lo64,
          extendVal, log2] at ha <;>
        first | exact ha | exact ha.2

/-- A successful guarded Q load authorizes every read of the allocated code
and rules out reads from the protected frame. -/
theorem withQMem_load_linesReads {ctx : FnCtx} {F Rd : BitVec 64 → Prop} {base : Sem}
    {d : Nat} {am : AMode} {fl : Clif.MemFlags} {ops : Array Operand} {regs : Array Reg}
    {i' : MInst} {s w : Arm.ArmState} {r : List CV × Arm.ArmState × Ctl}
    {ps ps' : PState} {ls : List Line}
    (hops : (MInst.load .fpuLoad128 (.vreg d .float) am fl).operands = .ok ops)
    (hok : AllocOk ops regs)
    (hasg : (MInst.load .fpuLoad128 (.vreg d .float) am fl).assign regs = .ok i')
    (hw : SameWorld F s w)
    (hs : E2E.withQMem F Rd ctx base (.load .fpuLoad128 (.vreg d .float) am fl)
      (useVals ops regs s) w = some r)
    (hl : i'.lines ctx ps = .ok (ls, ps')) (env : Env) :
    LinesReads env ls s (fun a => Rd a ∧ ¬ F a) := by
  cases ha : amodeAddr ctx.slotBase am 16 (useVals ops regs s) w with
  | none => simp [E2E.withQMem, ha] at hs
  | some a =>
    by_cases hg : Avoids F 16 a ∧ (∀ k < 16, Rd (a + BitVec.ofNat 64 k))
    · exact qLoad_reads hops hok hasg hw ha (fun k hk => ⟨hg.2 k hk, hg.1 k hk⟩) hl env
    · simp [E2E.withQMem, ha, hg] at hs

set_option maxHeartbeats 4000000 in
/-- Every emitted line of a successful guarded Q store is read-free. -/
theorem withQMem_store_linesReads {ctx : FnCtx} {F Rd P : BitVec 64 → Prop} {base : Sem}
    {d : Nat} {am : AMode} {fl : Clif.MemFlags} {ops : Array Operand} {regs : Array Reg}
    {i' : MInst} {s w : Arm.ArmState} {r : List CV × Arm.ArmState × Ctl}
    {ps ps' : PState} {ls : List Line}
    (hasg : (MInst.store .fpuStore128 (.vreg d .float) am fl).assign regs = .ok i')
    (hs : E2E.withQMem F Rd ctx base (.store .fpuStore128 (.vreg d .float) am fl)
      (useVals ops regs s) w = some r)
    (hl : i'.lines ctx ps = .ok (ls, ps')) (env : Env) : LinesReads env ls s P := by
  cases hu : useVals ops regs s with
  | nil => simp [E2E.withQMem, hu] at hs
  | cons v us =>
    cases ha : amodeAddr ctx.slotBase am 16 us w with
    | none => simp [E2E.withQMem, hu, ha] at hs
    | some a =>
      have hm := qMemAddr_of_amodeAddr ha
      cases hm <;> assign_inv hasg <;> exact mstore_q_reads hl env s

/-- A guarded native memory form runs its allocated segment under the
counted register-level machine, with reads outside both protected regions. -/
theorem runsAsNA_guardedQMem {R : RL} (hR : R.Wf) {Y : BitVec 64 → Prop} {base : Sem}
    {i i' : MInst} {d : Nat} {am : AMode} {fl : Clif.MemFlags} {ops : Array Operand}
    {regs : Array Reg}
    (hi : i = .load .fpuLoad128 (.vreg d .float) am fl ∨
      i = .store .fpuStore128 (.vreg d .float) am fl)
    (hops : i.operands = .ok ops) (hok : AllocOk ops regs) (hasg : i.assign regs = .ok i')
    (hm : QMemAddr am) :
    ∃ ls, (∀ ps, i'.lines R.ctx ps = .ok (ls, ps)) ∧ relaxLines R.far ls = ls ∧
      (∀ ln ∈ ls, ∃ x t, ln = .ins x t) ∧
      (∀ ds, i' ≠ .args ds) ∧ (∀ us, i' ≠ .rets us) ∧
      RunsAsNA R Y (fun env => execMInst R.ctx env) i' ls (fun s =>
        ∃ w r, SameWorld R.F s w ∧
          E2E.withQMem R.F (fun a => ¬ Y a) R.ctx base i (useVals ops regs s) w = some r) := by
  have hlines : LinesOk R.ctx i' ∧ (∀ ds, i' ≠ .args ds) ∧ (∀ us, i' ≠ .rets us) := by
    rcases hi with rfl | rfl
    · exact linesOk_assignedQLoad hm hasg
    · exact linesOk_assignedQStore hm hasg
  obtain ⟨⟨ls, hl, hins, hp, hinter⟩, hna, hnr⟩ := hlines
  refine ⟨ls, hl, relaxLines_plain hp, (fun ln h => ?_), hna, hnr,
    (runsAs_of_linesOkNA hR hl hins hinter).mono ?_⟩
  · obtain ⟨x, t, hx, _⟩ := hins ln h
    exact ⟨x, t, hx⟩
  · rintro s ⟨w, r, hw, hs⟩ env
    rcases hi with rfl | rfl
    · exact (withQMem_load_linesReads hops hok hasg hw hs (hl {}) env).mono
        (fun _ h => .inr (.inr (.inl ⟨h.2, h.1⟩)))
    · exact withQMem_store_linesReads hasg hs (hl {}) env

private theorem straightQMem_result {F : BitVec 64 → Prop} {ctx : FnCtx} {i : MInst}
    {us outs : List CV} {w w' : Arm.ArmState} {ctl : Ctl}
    (hs : straightSem F ctx i us w = some (outs, w', ctl)) :
    Arm.r .ERR w' = .None ∧ w'.program = w.program ∧ ctl = .next := by
  unfold straightSem at hs
  repeat' split at hs <;> try contradiction
  rename_i h
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨-, rfl, rfl⟩ := hs
  exact ⟨h.1, h.2, rfl⟩

/-- A successful guarded Q-memory step has a supported address, preserves
the program and error status, and falls through. -/
theorem withQMem_result {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {i : MInst} {d : Nat} {am : AMode} {fl : Clif.MemFlags} {us outs : List CV}
    {w w' : Arm.ArmState} {ctl : Ctl}
    (hi : i = .load .fpuLoad128 (.vreg d .float) am fl ∨
      i = .store .fpuStore128 (.vreg d .float) am fl)
    (herr : Arm.r .ERR w = .None)
    (hs : E2E.withQMem F Rd ctx base i us w = some (outs, w', ctl)) :
    QMemAddr am ∧ Arm.r .ERR w' = .None ∧ w'.program = w.program ∧ ctl = .next := by
  rcases hi with rfl | rfl
  · cases ha : amodeAddr ctx.slotBase am 16 us w with
    | none => simp [E2E.withQMem, ha] at hs
    | some a =>
      refine ⟨qMemAddr_of_amodeAddr ha, ?_⟩
      simp only [E2E.withQMem, ha] at hs
      split at hs
      · split at hs
        · exact straightQMem_result hs
        · cases hs; exact ⟨herr, rfl, rfl⟩
      · cases hs
  · cases us with
    | nil => simp [E2E.withQMem] at hs
    | cons v us =>
      cases ha : amodeAddr ctx.slotBase am 16 us w with
      | none => simp [E2E.withQMem, ha] at hs
      | some a =>
        refine ⟨qMemAddr_of_amodeAddr ha, ?_⟩
        simp only [E2E.withQMem, ha] at hs
        split at hs
        · split at hs
          · exact straightQMem_result hs
          · cases hs
            exact ⟨Arm.r_of_write_mem_bytes.trans herr, Arm.write_mem_bytes_program _ _, rfl⟩
        · cases hs

/-- A successful guarded native memory operation reestablishes the
register-level relation at the next operation of the allocated function. -/
theorem realizes_guardedQMemNAF {R : RL} (hR : R.Wf) {Y : BitVec 64 → Prop} {base : Sem}
    {s w w' : Arm.ArmState} {b k j d : Nat} {allocs : Array Loc} {its : List RItem}
    {m : Loc → CV} {ps : PState} {T : List Line} {vb : VBlock}
    {i : MInst} {am : AMode} {fl : Clif.MemFlags} {ops : Array Operand} {outs : List CV}
    {ctl : Ctl}
    (hq : QW R s j ps T (.run ⟨b, .op k allocs :: its, m, w⟩))
    (hvb : R.vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some i)
    (hform : i = .load .fpuLoad128 (.vreg d .float) am fl ∨
      i = .store .fpuStore128 (.vreg d .float) am fl)
    (hops : i.operands = .ok ops) (hsz : allocs.size = ops.size)
    (hsem : E2E.withQMem R.F (fun a => ¬ Y a) R.ctx base i
      (((ops.zip allocs).toList.filter (·.1.isUse)).map (m ·.2)) w = some (outs, w', ctl))
    (hlen : outs.length = ((ops.zip allocs).toList.filter (·.1.isDef)).length)
    (hk : k + 1 < vb.insts.size) :
    ∃ steps c', MStep R.vc (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx base) ckeep R.rf
        (.run ⟨b, .op k allocs :: its, m, w⟩) c' ∧
      R.SegNA Y s j ps T (.run ⟨b, .op k allocs :: its, m, w⟩) c' steps ∧ R.FRFree s steps := by
  have hsr := q_stRel hq.q
  have herr : Arm.r .ERR w = .None := by
    rw [← hsr.world.1 .ERR (by simp [Masked]), hsr.err]
  obtain ⟨hm, he, hp, rfl⟩ := withQMem_result hform herr hsem
  have hW' := And.intro he hp
  refine realizes_op_core_relaxXNAF hR hq hvb hi hops hsz hsem hlen hk
    (exec := fun env => execMInst R.ctx env) ?_ (Pre := fun u => u = s) rfl ?_ hW'
  · intro env
    have hs : OperandsSound R.F (execMInst R.ctx env)
        (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx base) i := by
      rcases hform with rfl | rfl
      · exact E2E.os_withQMem_load d am fl
      · exact E2E.os_withQMem_store d am fl
    exact (hs.at (fun _ => RL.FK_F) s).toI _
  · intro regs i' hasg hal _ hs
    obtain ⟨c, wh, hst⟩ := hs
    have hc : i.clobbers = [] := by rcases hform with rfl | rfl <;> rfl
    have hok := allocOk_of_checkStatic (hc ▸ hst)
    obtain ⟨ls, hl, hrel, hins, hna, hnr, hrun⟩ :=
      runsAsNA_guardedQMem (Y := Y) (base := base) hR hform hops hok hasg hm
    refine ⟨ls, hl, hrel, hins, hna, hnr, hrun.mono ?_⟩
    intro u rfl
    have hsr := q_stRel hq.q
    refine ⟨w, (outs, w', .next), hsr.world, ?_⟩
    have hstore : ∀ r, r.allocatable = true → m (.reg r) = regVal u r := fun r hr =>
      hsr.store (.reg r) (fun r' e => by cases e; exact hr) trivial
    rw [hal, useVals_of_store hst hstore] at hsem
    exact hsem

end Backend.Proof
