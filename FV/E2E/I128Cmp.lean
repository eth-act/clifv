import FV.E2E.I128CmpArm
import FV.E2E.I128CmpSource

namespace E2E.I128Cmp
open Backend Backend.Proof

private theorem caller_ne {n : Nat} (lo : 19 ≤ n) (hi : n < 32) :
    ¬ IsCaller (.GPR (BitVec.ofNat 5 n)) := by
  rintro ⟨r, h⟩
  have he := congrArg BitVec.toNat (Arm.StateField.GPR.inj h)
  have hr : r.val < 32 := by have := r.isLt; omega
  simp only [rn, BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hr] at he
  have := r.isLt
  omega

private theorem run_eq (f : Arm.ArmState → Arm.ArmState) :
    ∀ (n : Nat) (s : Arm.ArmState), runX f n s = iterN f n s
  | 0, _ => rfl
  | n + 1, s => run_eq f n (f s)

private theorem instr_sizes (ls : List Line) (h : ∀ ln ∈ ls, ln.size = 4) :
    (ls.map Line.size).sum = 4 * ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h l (by simp), ih (fun ln hin => h ln (by simp [hin]))]
    omega

private theorem label_sizes (xs : List Lbl) : (xs.map (Line.size ∘ Line.label)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa [Line.size] using ih

/-- The prefix may write caller-saved registers and flags. Only these parts of its
state are needed to prove the ABI return; program/PC/error are handled by `StepsOk`. -/
structure KeepsAbi (s t : Arm.ArmState) : Prop where
  mem : t.mem = s.mem
  lr : xreg 30 t = xreg 30 s
  sp : spv t = spv s
  savedX : ∀ n ∈ calleeSavedX, xreg n t = xreg n s
  savedV : ∀ n, 8 ≤ n → n < 16 →
    (Arm.r (.SFP (BitVec.ofNat 5 n)) t).setWidth 64 = (Arm.r (.SFP (BitVec.ofNat 5 n)) s).setWidth 64

theorem KeepsAbi.trans {s t u : Arm.ArmState} (h : KeepsAbi s t) (g : KeepsAbi t u) : KeepsAbi s u :=
  ⟨g.mem.trans h.mem, g.lr.trans h.lr, g.sp.trans h.sp, fun n hn => (g.savedX n hn).trans (h.savedX n hn),
    fun n lo hi => (g.savedV n lo hi).trans (h.savedV n lo hi)⟩

theorem Keeps.abi {s t : Arm.ArmState} (h : Keeps s t) : KeepsAbi s t := by
  refine ⟨h.1, h.2 _ (by decide) (by simp) (caller_ne (by decide) (by decide)),
    h.2 _ (by decide) (by simp) (caller_ne (by decide) (by decide)), ?_, ?_⟩
  · intro n hn
    simp only [calleeSavedX, List.mem_map, List.mem_range] at hn
    obtain ⟨q, hq, rfl⟩ := hn
    exact h.2 _ (by simp) (by simp) (caller_ne (by omega) (by omega))
  · intro n _ _
    exact congrArg (BitVec.setWidth 64) (h.2 (.SFP n) (by simp) (by simp) (by rintro ⟨_, he⟩; cases he))

/-- Execute a checked instruction prefix and its encoded `ret`. Labels at the return
address have no runtime cost; there may be no intervening instruction or data. -/
theorem leaf_run_abi {fa : FnAsm} {fb : FnBin} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {l : Lbl} {body : List Line} {labels : List Lbl}
    {good : Arm.ArmState → Prop} (hl : fa.layout = .ok fb)
    (hshape : fa.lines.toList = .label l :: (body ++ labels.map .label ++ [.ins .ret]))
    (hent : AbiEntry fb base ra s)
    (hBodyLines : ∀ ln ∈ body, ∃ i tr, ln = .ins i tr ∧ i.hooked = false)
    (hBody : ∀ env, ∃ t, StepsOk env body s t ∧ KeepsAbi s t ∧ good t)
    (post : ∀ t, good t → good (Arm.w .PC (xreg 30 t) t)) :
    let final := runX (ArmStepX X H fa) (body.length + 1) s
    ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ good final := by
  dsimp only
  obtain ⟨lm, hm⟩ := FnAsm.layout_labelOffsets hl
  have fit : 4 * fb.words.size ≤ 2 ^ 64 := by have := hent.fits; omega
  obtain ⟨t, steps, keep, hg⟩ := hBody ⟨0, (lm[·]?)⟩
  have hAt : ∀ k ln, body[k]? = some ln → fa.lines.toList[1 + k]? = some ln := by
    intro k ln hk
    rw [hshape, Nat.add_comm 1, List.getElem?_cons_succ, List.append_assoc,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
    exact hk
  have hHook : ∀ i tr, Line.ins i tr ∈ body → i.hooked = false := by
    intro i tr hi
    obtain ⟨j, tj, he, hh⟩ := hBodyLines _ hi
    cases he
    exact hh
  have startOff : lineOffset fa.lines.toList 1 = 0 := by simp [hshape, lineOffset, Line.size]
  have run : iterN (ArmStepX X H fa) body.length s = t :=
    iterN_execLines hl hm fit body 1 s t hAt hHook hent.program
      (by rw [startOff]; simpa using hent.pc) hent.err
      (by rw [startOff]; exact stepsOk_interOk steps hent.err)
      (by rw [startOff]; exact steps.exec)
  let j := 1 + (body ++ labels.map Line.label).length
  have endOff : lineOffset fa.lines.toList j = 4 * body.length := by
    have ht : (body ++ labels.map Line.label ++ [Line.ins Insn.ret]).take
        (body ++ labels.map Line.label).length = body ++ labels.map Line.label := List.take_left
    have hsize : ∀ ln ∈ body, ln.size = 4 := by
      intro ln h
      obtain ⟨i, tr, rfl, _⟩ := hBodyLines ln h
      rfl
    have hsum := instr_sizes body hsize
    rw [hshape, show j = (body ++ labels.map Line.label).length + 1 by unfold j; omega, lineOffset,
      List.take_succ_cons, ht, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_map,
      label_sizes, hsum]
    simp [Line.size]
  have pc : Arm.r .PC t = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j) := by
    rw [steps.pc, hent.pc, endOff]
  have retLine : fa.lines.toList[j]? = some (.ins .ret) := by
    rw [hshape, show j = (body ++ labels.map Line.label).length + 1 by unfold j; omega,
      List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  let envR : Env := ⟨lineOffset fa.lines.toList j, (lm[·]?)⟩
  obtain ⟨a, ha, step⟩ := armStepX_ins (X := X) (H := H) hl hm fit retLine rfl
    (steps.err.2.trans hent.program) pc (steps.err.1.trans hent.err)
  obtain ⟨a', ha', hexec⟩ := exec_ret envR t
  change Insn.ret.toArmInst envR = .ok a at ha
  rw [ha] at ha'; cases ha'
  have final : runX (ArmStepX X H fa) (body.length + 1) s = Arm.w .PC (xreg 30 t) t := by
    rw [run_eq, iterN_one_succ, run, step, hexec]
  rw [final]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, post _ hg⟩
  · rw [Arm.r_of_w_same]
    exact keep.lr.trans hent.lr
  · simpa only [Arm.r_of_w_different (by decide : Arm.StateField.ERR ≠ .PC)] using steps.err.1.trans hent.err
  · change Arm.r (.GPR 31#5) (Arm.w .PC (xreg 30 t) t) = Arm.r (.GPR 31#5) s
    rw [Arm.r_of_w_different (by decide : Arm.StateField.GPR 31#5 ≠ .PC)]
    exact keep.sp
  · intro n hn
    simpa only [xreg, Arm.r_of_w_different (by simp : Arm.StateField.GPR (BitVec.ofNat 5 n) ≠ .PC)] using
      keep.savedX n hn
  · intro n lo hi
    simpa only [Arm.r_of_w_different (by simp : Arm.StateField.SFP (BitVec.ofNat 5 n) ≠ .PC)] using keep.savedV n lo hi
  · simpa only [Arm.ArmState.mem_w_eq_mem] using keep.mem
  · simpa only [Arm.w_program] using steps.err.2

/-- Integer-only specialization of the checked leaf runner. -/
theorem leaf_run {fa : FnAsm} {fb : FnBin} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {l : Lbl} {body : List Line} {labels : List Lbl}
    {good : Arm.ArmState → Prop} (hl : fa.layout = .ok fb)
    (hshape : fa.lines.toList = .label l :: (body ++ labels.map .label ++ [.ins .ret]))
    (hent : AbiEntry fb base ra s)
    (hBodyLines : ∀ ln ∈ body, ∃ i tr, ln = .ins i tr ∧ i.hooked = false)
    (hBody : ∀ env, ∃ t, StepsOk env body s t ∧ Keeps s t ∧ good t)
    (post : ∀ t, good t → good (Arm.w .PC (xreg 30 t) t)) :
    let final := runX (ArmStepX X H fa) (body.length + 1) s
    ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ good final :=
  leaf_run_abi hl hshape hent hBodyLines
    (fun env => let ⟨t, st, keep, h⟩ := hBody env; ⟨t, st, keep.abi, h⟩) post

/-- The only admitted comparison bodies are the exact native SUBS/CCMP or SUBS/SBCS
sequence for these argument registers, with the appropriate CSET condition. -/
def body (cc : Clif.IntCC) (rs : Registers := Registers.arguments) : List Line :=
  flagsFor cc rs ++ [.ins (.cset (.x 0) (cond cc))]

theorem bodyLines (cc : Clif.IntCC) (rs : Registers) : ∀ ln ∈ body cc rs, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  cases cc <;> simp only [body, flagsFor, flagsCode, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with h | h | h <;> subst ln <;> exact ⟨_, _, rfl, rfl⟩

theorem bodyStepsWord (env : Env) (s : Arm.ArmState) (cc : Clif.IntCC) (rs : Registers) :
    ∃ t, StepsOk env (body cc rs) s t ∧ Keeps s t ∧
      xreg 0 t = if Clif.Sem.intcc cc
        (xreg rs.xh.val s ++ xreg rs.xl.val s) (xreg rs.yh.val s ++ xreg rs.yl.val s) then 1#64 else 0#64 := by
  let r := if swapped cc then rs.swap else rs
  obtain ⟨u, hu, huKeep, huFlags⟩ := flags_steps env (eqChain cc) r s
  obtain ⟨t, ht, htKeep, htResult⟩ := cset_steps { env with pc := env.pc + 4 * (flagsCode (eqChain cc) r).length } cc u
  refine ⟨t, StepsOk.append hu ht, huKeep.trans htKeep, ?_⟩
  let xl := xreg rs.xl.val s; let xh := xreg rs.xh.val s
  let yl := xreg rs.yl.val s; let yh := xreg rs.yh.val s
  have he := condition cc xl xh yl yh
  have hc : Arm.ConditionHolds (cond cc).bits u = Clif.Sem.intcc cc (xh ++ xl) (yh ++ yl) := by
    rw [huFlags]
    cases hs : swapped cc <;> simpa only [r, hs, Bool.false_eq_true, ite_false, ite_true,
      Registers.swap, xl, xh, yl, yh] using he
  rw [htResult, hc]

theorem bodySteps (env : Env) (s : Arm.ArmState) (cc : Clif.IntCC) (rs : Registers) :
    ∃ t, StepsOk env (body cc rs) s t ∧ Keeps s t ∧
      (xreg 0 t).setWidth 8 = Clif.Sem.bool8 (Clif.Sem.intcc cc
        (xreg rs.xh.val s ++ xreg rs.xl.val s) (xreg rs.yh.val s ++ xreg rs.yl.val s)) := by
  obtain ⟨t, steps, keep, h⟩ := bodyStepsWord env s cc rs
  refine ⟨t, steps, keep, ?_⟩
  rw [h]
  cases Clif.Sem.intcc cc (xreg rs.xh.val s ++ xreg rs.xl.val s)
    (xreg rs.yh.val s ++ xreg rs.yl.val s) <;> rfl

structure Machine (fa : FnAsm) (cc : Clif.IntCC) where
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (body cc ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

private def checkMachine (fa : FnAsm) (cc : Clif.IntCC) : Option (Machine fa cc) := do
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (body cc ++ [.ins .ret]) then
    match hbin : fa.layout with
    | .ok bin => if hc : bin.relocs = [] ∧ bin.traps = [] then some ⟨l, bin, hbin, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa source.cc

/-- Admit native i128 comparison by checking both the original source and laid-out stock artifact. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  return ⟨source, ← checkMachine fa source.cc⟩

theorem backend_correct_i128_cmp {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f (arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) 4 s
    Clif.runLoop env p (fuel + 2) cs = .returned [⟨.i8, (xreg 0 final).setWidth 8⟩] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, bits⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.machine.layout (by simpa using a.machine.shape) entry (bodyLines a.source.cc Registers.arguments)
    (fun env => bodySteps env s a.source.cc Registers.arguments)
    (good := fun t => (xreg 0 t).setWidth 8 = (result a.source.cc s).bits)
    (fun _ h => by simpa only [xreg, Arm.r_of_w_different (by decide : Arm.StateField.GPR 0#5 ≠ .PC)] using h)
  change (runX (ArmStepX X H fa) 4 s).mem = s.mem at mem
  change (runX (ArmStepX X H fa) 4 s).program = s.program at program
  change ArmRet ra s (runX (ArmStepX X H fa) 4 s) at ret
  change (xreg 0 (runX (ArmStepX X H fa) 4 s)).setWidth 8 = (result a.source.cc s).bits at bits
  have value := congrArg (fun b : BitVec 8 => (⟨.i8, b⟩ : Clif.Val)) bits
  change (⟨.i8, (xreg 0 (runX (ArmStepX X H fa) 4 s)).setWidth 8⟩ : Clif.Val) = result a.source.cc s at value
  rw [value]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128Cmp
