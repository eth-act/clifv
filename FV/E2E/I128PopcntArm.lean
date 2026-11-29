import FV.E2E.I128PopcntBits
import FV.E2E.I128WideUnaryArm

namespace E2E.I128WideUnary
open Backend Backend.Proof

private def toFp : Insn := .fmovToFp .size64 (.v 4) (.x 0)
private def highLane : Insn := .movToVec .size64x2 (.v 4) (.x 1) 1
private def cnt : Insn := .cnt .size8x16 (.v 7) (.v 4)
private def addv : Insn := .vecLanes .addv .size8x16 (.v 16) (.v 7)
private def fromFp : Insn := .umov .size8 (.x 0) (.v 16) 0

def popBody : List Line := [toFp, highLane, cnt, addv, fromFp, clearHi].map (fun i => .ins i)

private def vv (d : BitVec 5) (s : Arm.ArmState) : BitVec 128 := Arm.r (.SFP d) s
private def putV (d : BitVec 5) (v : BitVec 128) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w (.SFP d) v (I128Cmp.nextPC s s)

private theorem putV_steps {env : Env} {i : Insn} {a : Arm.ArmInst} {s : Arm.ArmState}
    {d : BitVec 5} {v : BitVec 128} (hi : i.toArmInst env = .ok a)
    (he : Arm.exec_inst a s = putV d v s) : StepsOk env [.ins i] s (putV d v s) := by
  exact I128Cmp.stepsOne hi he
    (by simp [putV, I128Cmp.nextPC, Arm.r_of_w_same, Arm.r_of_w_different])
    (by simp [putV, I128Cmp.nextPC, Arm.r_of_w_different])

private theorem putV_abi (d : BitVec 5) (v : BitVec 128) (s : Arm.ArmState)
    (hd : d.toNat < 8 ∨ 16 ≤ d.toNat) : I128Cmp.KeepsAbi s (putV d v s) := by
  refine ⟨by simp [putV, I128Cmp.nextPC, Arm.ArmState.mem_w_eq_mem], ?_, ?_, ?_, ?_⟩
  · simp [xreg, putV, I128Cmp.nextPC, Arm.r_of_w_different]
  · simp [spv, putV, I128Cmp.nextPC, Arm.r_of_w_different]
  · intro n _
    simp [xreg, putV, I128Cmp.nextPC, Arm.r_of_w_different]
  · intro n hn hn'
    have he : BitVec.ofNat 5 n ≠ d := by
      intro eq
      have h := congrArg BitVec.toNat eq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 32 by omega)] at h
      omega
    simp [putV, I128Cmp.nextPC, Arm.r_of_w_different, he]

private theorem lane_one (x y : BitVec 64) : Arm.elem_set (x.setWidth 128) 1 64 y = y ++ x := by
  simp only [Arm.elem_set, Arm.BitVec.partInstall]
  bv_bits

private theorem toFp_step (env : Env) (s : Arm.ArmState) :
    StepsOk env [.ins toFp] s (putV 4#5 ((xreg 0 s).setWidth 128) s) := by
  apply putV_steps (a := .DPSFP (.Conversion_between_FP_and_Int
    { sf := 1, S := 0, ftype := 1, rmode := 0, opcode := 7, Rn := 0, Rd := 4 })) rfl
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPSFP.exec_conversion_between_FP_and_Int,
    Arm.DPSFP.exec_fmov_general, Arm.DPSFP.fmov_general_aux, Arm.Vpart_write, Arm.read_gpr_zr,
    Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.write_sfp, xreg, putV, I128Cmp.nextPC,
    Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .SFP 4#5)]

private theorem highLane_step (env : Env) (s : Arm.ArmState) :
    StepsOk env [.ins highLane] s (putV 4#5 (Arm.elem_set (vv 4#5 s) 1 64 (xreg 1 s)) s) := by
  apply putV_steps (a := .DPSFP (.Advanced_simd_copy { Q := 1, op := 0, imm5 := 24, imm4 := 3, Rn := 1, Rd := 4 })) rfl
  have go24 : Arm.lowest_set_bit.go 0 24#5 = 3 := by
    iterate 3 rw [Arm.lowest_set_bit.go, ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [Arm.lowest_set_bit.go, ite_eq_right (by decide), ite_eq_left (by decide)]
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPSFP.exec_advanced_simd_copy, Arm.DPSFP.exec_ins_general,
    Arm.read_gpr_zr, Arm.read_gpr, Arm.read_sfp, Arm.read_pc, Arm.write_pc, Arm.write_sfp,
    Arm.lowest_set_bit, go24, xreg, vv, putV, I128Cmp.nextPC]
  have sz : 8 <<< Arm.lowest_set_bit.go 0 24#5 = 64 := by rw [go24]; rfl
  generalize (8 <<< Arm.lowest_set_bit.go 0 24#5) = n at sz ⊢
  subst n
  rfl

private theorem cnt_step (env : Env) (s : Arm.ArmState) :
    StepsOk env [.ins cnt] s (putV 7#5 (Arm.DPSFP.cnt_aux 0 16 (vv 4#5 s) 0#128) s) := by
  apply putV_steps (a := .DPSFP (.Advanced_simd_two_reg_misc { Q := 1, U := 0, size := 0, opcode := 5, Rn := 4, Rd := 7 })) rfl
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPSFP.exec_advanced_simd_two_reg_misc, Arm.DPSFP.exec_cnt,
    Arm.read_sfp, Arm.read_pc, Arm.write_pc, Arm.write_sfp, vv, putV, I128Cmp.nextPC,
    Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .SFP 7#5)]

private theorem addv_step (env : Env) (s : Arm.ArmState) :
    StepsOk env [.ins addv] s (putV 16#5 ((Arm.DPSFP.addv_aux 0 16 8 (vv 7#5 s) 0#8).setWidth 128) s) := by
  apply putV_steps (a := .DPSFP (.Advanced_simd_across_lanes { Q := 1, U := 0, size := 0, opcode := 27, Rn := 7, Rd := 16 })) rfl
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPSFP.exec_advanced_simd_across_lanes, Arm.DPSFP.exec_addv,
    Arm.read_sfp, Arm.read_pc, Arm.write_pc, Arm.write_sfp, vv, putV, I128Cmp.nextPC,
    Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .SFP 16#5)]

private theorem fromFp_step (env : Env) (s : Arm.ArmState) :
    StepsOk env [.ins fromFp] s (I128Cond.put 0 (((vv 16#5 s).setWidth 8).setWidth 64) s) := by
  apply I128Cond.ins_put (a := .DPSFP (.Advanced_simd_copy { Q := 0, op := 0, imm5 := 1, imm4 := 7, Rn := 16, Rd := 0 })) rfl
  have go1 : Arm.lowest_set_bit.go 0 1#5 = 0 := by
    rw [Arm.lowest_set_bit.go, ite_eq_right (by decide), ite_eq_left (by decide)]
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPSFP.exec_advanced_simd_copy, Arm.DPSFP.exec_smov_umov,
    Arm.read_sfp, Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, Arm.write_gpr, Arm.lowest_set_bit,
    go1, Arm.BitVec.lsb, Arm.elem_get, vv, I128Cond.put, I128Cmp.nextPC, I128Cmp.rn]
  have sz : 8 <<< Arm.lowest_set_bit.go 0 1#5 = 8 := by rw [go1]; rfl
  generalize (8 <<< Arm.lowest_set_bit.go 0 1#5) = n at sz ⊢
  subst n
  have low (v : BitVec 128) : (v.setWidth 64).extractLsb' 0 8 = v.setWidth 8 := by
    change (v.setWidth 64).setWidth 8 = v.setWidth 8
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  rw [low]

theorem popBody_steps (env : Env) (s : Arm.ArmState) :
    ∃ t, StepsOk env popBody s t ∧ I128Cmp.KeepsAbi s t ∧
      xreg 1 t ++ xreg 0 t = Clif.Sem.popcnt (xreg 1 s ++ xreg 0 s) := by
  let lo := xreg 0 s; let hi := xreg 1 s
  let a := putV 4#5 (lo.setWidth 128) s
  let b := putV 4#5 (hi ++ lo) a
  let c := putV 7#5 (Arm.DPSFP.cnt_aux 0 16 (hi ++ lo) 0#128) b
  let p := nativePopcount (hi ++ lo)
  let d := putV 16#5 (p.setWidth 128) c
  let f := I128Cond.put 0 (p.setWidth 64) d
  let t := I128Cond.put 1 0 f
  have ha : StepsOk env [.ins toFp] s a := toFp_step env s
  have hb : StepsOk { env with pc := env.pc + 4 } [.ins highLane] a b := by
    simpa [a, b, lo, hi, vv, putV, I128Cmp.nextPC, xreg, Arm.r_of_w_different, Arm.r_of_w_same, lane_one] using
      highLane_step { env with pc := env.pc + 4 } a
  have hc : StepsOk { env with pc := env.pc + 8 } [.ins cnt] b c := by
    simpa [b, c, vv, putV, Arm.r_of_w_same] using cnt_step { env with pc := env.pc + 8 } b
  have hd : StepsOk { env with pc := env.pc + 12 } [.ins addv] c d := by
    simpa [c, d, p, vv, putV, Arm.r_of_w_same, nativePopcount] using addv_step { env with pc := env.pc + 12 } c
  have hf : StepsOk { env with pc := env.pc + 16 } [.ins fromFp] d f := by
    simpa [d, f, vv, putV, Arm.r_of_w_same, BitVec.setWidth_setWidth_of_le] using
      fromFp_step { env with pc := env.pc + 16 } d
  have ht : StepsOk { env with pc := env.pc + 20 } [.ins clearHi] f t := clearHi_steps _ f
  have chain : StepsOk env popBody s t := by
    unfold popBody
    exact StepsOk.append ha (StepsOk.append hb (StepsOk.append (by simpa [Nat.add_assoc] using hc)
      (StepsOk.append (by simpa [Nat.add_assoc] using hd)
        (StepsOk.append (by simpa [Nat.add_assoc] using hf) (by simpa [Nat.add_assoc] using ht)))))
  have kab : I128Cmp.KeepsAbi s b := (putV_abi _ _ _ (by decide)).trans (putV_abi _ _ _ (by decide))
  have kcd : I128Cmp.KeepsAbi b d := (putV_abi _ _ _ (by decide)).trans (putV_abi _ _ _ (by decide))
  have kft : I128Cmp.KeepsAbi d t := ((I128Cond.put_keeps 0 _ d).abi).trans (I128Cond.put_keeps 1 _ f).abi
  refine ⟨t, chain, kab.trans (kcd.trans kft), ?_⟩
  rw [show xreg 1 t = 0 from I128Cond.put_same 1 0 f,
    show xreg 0 t = p.setWidth 64 from (I128Cond.put_other (by decide) _ _).trans (I128Cond.put_same 0 _ d)]
  exact nativePopcount_eq hi lo

end E2E.I128WideUnary
