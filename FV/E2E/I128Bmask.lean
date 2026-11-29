import FV.E2E.I128CondArm

namespace E2E.I128Cond
open Backend Backend.Proof E2E.I128Cmp

inductive Width where | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq

def Width.ty : Width → Clif.Ty
  | .w8 => .i8 | .w16 => .i16 | .w32 => .i32 | .w64 => .i64 | .w128 => .i128

def Width.ofTy : Clif.Ty → Option Width
  | .i8 => some .w8 | .i16 => some .w16 | .i32 => some .w32 | .i64 => some .w64
  | .i128 => some .w128 | _ => none

def Width.bits (w : Width) (r : Nat) (s : Arm.ArmState) : BitVec w.ty.width :=
  match w with
  | .w128 => xreg (r+1) s ++ xreg r s
  | .w8 => (xreg r s).setWidth 8
  | .w16 => (xreg r s).setWidth 16
  | .w32 => (xreg r s).setWidth 32
  | .w64 => xreg r s

def Width.read (w : Width) (r : Nat) (s : Arm.ArmState) : Clif.Val := ⟨w.ty, w.bits r s⟩

theorem Width.read_pc (w : Width) (r : Nat) (s : Arm.ArmState) (pc : BitVec 64) :
    w.read r (Arm.w .PC pc s) = w.read r s := by
  cases w <;> simp [Width.read, Width.bits, xreg, Arm.r_of_w_different]

theorem pair_truth (lo hi : BitVec 64) : Clif.Sem.truthy (lo ||| hi) = Clif.Sem.truthy (hi ++ lo) := by
  have h : lo ||| hi = 0#64 ↔ lo = 0#64 ∧ hi = 0#64 := by
    constructor
    · intro he
      have h' : ∀ i, i < 64 → lo.getLsbD i = false ∧ hi.getLsbD i = false := by
        intro i hi'
        have e := congrArg (fun b : BitVec 64 => b.getLsbD i) he
        change (lo ||| hi).getLsbD i = (0#64).getLsbD i at e
        simpa only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] using e
      exact ⟨BitVec.eq_of_getLsbD_eq (fun i h'₁ => by simpa using (h' i h'₁).1),
        BitVec.eq_of_getLsbD_eq (fun i h'₁ => by simpa using (h' i h'₁).2)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hh : hi ++ lo = 0#128 ↔ hi = 0#64 ∧ lo = 0#64 := by
    constructor
    · intro he
      exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_zero] using
                congrArg (fun b : BitVec 128 => b.extractLsb' 64 64) he,
        by simpa only [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_zero] using
          congrArg (fun b : BitVec 128 => b.extractLsb' 0 64) he⟩
    · rintro ⟨rfl, rfl⟩; rfl
  unfold Clif.Sem.truthy bne
  have e : (lo ||| hi == 0#64) = (hi ++ lo == 0#128) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, h, hh, and_comm]
  exact congrArg Bool.not e

def cmpTruth (w : Width) : List Line :=
  match w with
  | .w128 => [.ins (orr 3), .ins (cmpImm true 3 0)]
  | .w64 => [.ins (cmpImm true 0 0)]
  | .w32 => [.ins (cmpImm false 0 0)]
  | .w16 => [.ins (narrowAnd .half), .ins (cmpImm false 2 0)]
  | .w8 => [.ins (narrowAnd .byte), .ins (cmpImm false 2 0)]

theorem cmpTruth_lines (w : Width) : ∀ ln ∈ cmpTruth w, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  cases w <;> simp only [cmpTruth, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    first | (rcases h with h | h <;> subst ln <;> exact ⟨_, _, rfl, rfl⟩) | (subst ln; exact ⟨_, _, rfl, rfl⟩)

theorem cmpTruth_ne (s : Arm.ArmState) (w : Bool) (a : BitVec 64) :
    Arm.ConditionHolds Cond.ne.bits (withFlags s (cmpPS w a 0)) =
      if w then Clif.Sem.truthy a else Clif.Sem.truthy (a.setWidth 32) := by
  unfold withFlags
  rw [conditionHolds_write_pstate]
  cases w
  · exact condOn_cmp_32 .ne _ _
  · exact condOn_cmp_64 .ne _ _

private theorem narrowed_truth (n : Narrow) (x : BitVec 64) :
    Clif.Sem.truthy ((n.val x).setWidth 32) = Clif.Sem.truthy (x.setWidth n.width) := by
  have hw : n.width ≤ 32 := by cases n <;> decide
  have hh : ((n.val x).setWidth 32).toNat = (x.setWidth n.width).toNat := by
    rw [Narrow.val, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (x.setWidth n.width).isLt (Nat.pow_le_pow_right (by decide) hw))]
  unfold Clif.Sem.truthy bne
  have e : (((n.val x).setWidth 32) == 0#32) = ((x.setWidth n.width) == 0#n.width) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [BitVec.toNat_eq, BitVec.toNat_eq, BitVec.toNat_zero, BitVec.toNat_zero, hh]
  exact congrArg Bool.not e

private theorem narrow_cmpTruth (e : Env) (s : Arm.ArmState) (n : Narrow) :
    ∃ t, StepsOk e [.ins (narrowAnd n), .ins (cmpImm false 2 0)] s t ∧ Keeps s t ∧
      Arm.ConditionHolds Cond.ne.bits t = Clif.Sem.truthy ((xreg 0 s).setWidth n.width) := by
  let v := n.val (xreg 0 s)
  let u := put 2 v s
  let p := cmpPS false v 0
  have h := cmpImm_steps {e with pc := e.pc + 4} u false 2 0 (by decide)
  rw [put_same 2 v s] at h
  exact ⟨withFlags u p, StepsOk.append (narrow_and_steps e s n) h,
    (put_keeps 2 v s).trans (keeps_flags u p), (cmpTruth_ne u false v).trans (narrowed_truth n _)⟩

theorem cmpTruth_steps (e : Env) (s : Arm.ArmState) (w : Width) :
    ∃ t, StepsOk e (cmpTruth w) s t ∧ Keeps s t ∧ Arm.ConditionHolds Cond.ne.bits t = Clif.Sem.truthy (w.bits 0 s) := by
  cases w with
  | w8 => exact narrow_cmpTruth e s .byte
  | w16 => exact narrow_cmpTruth e s .half
  | w32 =>
    exact ⟨_, cmpImm_steps e s false 0 0 (by decide), keeps_flags .., cmpTruth_ne s false _⟩
  | w64 =>
    exact ⟨_, cmpImm_steps e s true 0 0 (by decide), keeps_flags .., cmpTruth_ne s true _⟩
  | w128 =>
    let v := xreg 0 s ||| xreg 1 s
    let u := put 3 v s
    let p := cmpPS true v 0
    have h := cmpImm_steps {e with pc := e.pc+4} u true 3 0 (by decide)
    rw [put_same 3 v s] at h
    exact ⟨withFlags u p, StepsOk.append (orr_steps e s 3) h, (put_keeps 3 v s).trans (keeps_flags u p),
      (cmpTruth_ne u true v).trans (pair_truth _ _)⟩

end E2E.I128Cond

namespace E2E.I128Bmask
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

structure Source (f : Clif.Function) where
  input : Width
  output : Width
  block : Clif.Block
  x : Clif.ValueId
  dst : Clif.ValueId
  blocks : f.blocks = [block]
  params : block.params = [(x, input.ty)]
  body : block.body = [⟨[dst], .bmask output.ty x⟩]
  ret : block.term = .ret [dst]
  slots : f.slots = []
  signature : f.sig.params = [{ty := input.ty}] ∧ f.sig.returns = [{ty := output.ty}]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x, it)] := b.params | none
  let [⟨[dst], .bmask ot _⟩] := b.body | none
  let i ← Width.ofTy it
  let o ← Width.ofTy ot
  guard (i == .w128 || o == .w128)
  if h : f.blocks = [b] ∧ b.params = [(x, i.ty)] ∧ b.body = [⟨[dst], .bmask o.ty x⟩] ∧
      b.term = .ret [dst] ∧ f.slots = [] ∧ f.sig.params = [{ty := i.ty}] ∧ f.sig.returns = [{ty := o.ty}] then
    let ⟨hb, hp, hi, ht, hs, ha, hr⟩ := h
    some ⟨i, o, b, x, dst, hb, hp, hi, ht, hs, ha, hr⟩
  else none

def value (i o : Width) (s : Arm.ArmState) : Clif.Val := ⟨o.ty, Clif.Sem.bmask (i.bits 0 s)⟩

theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entered : ClifEntry f [a.input.read 0 s] cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 2) cs = .returned [value a.input a.output s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = Clif.Regs.empty.set a.x (a.input.read 0 s) := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [a.output.ty] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  simp [Clif.runLoop_succ, Clif.step, hbody, a.body, Clif.evalInst, Clif.Frame.get,
    regs, Width.read, Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.continueWith, value,
    hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany, Clif.returnValues, hr, Clif.checkTys, hs, hm, entered.callers]

def consumer (o : Width) : List Line :=
  if o = .w128 then [.ins (maskSet 1), .ins copyHigh] else [.ins (maskSet 0)]

def code (i o : Width) : List Line := cmpTruth i ++ consumer o

private theorem linesOk (i o : Width) : ∀ ln ∈ code i o, ∃ a tr, ln = .ins a tr ∧ a.hooked = false := by
  intro ln h
  rcases List.mem_append.mp h with hin | hout
  · exact cmpTruth_lines i ln hin
  · cases o <;> simp only [consumer, reduceCtorEq, ite_false, ite_true,
      List.mem_cons, List.not_mem_nil, or_false] at hout <;>
        first | (rcases hout with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩) | (subst ln; exact ⟨_, _, rfl, rfl⟩)

private theorem consumed (e : Env) (u : Arm.ArmState) (o : Width) :
    ∃ t, StepsOk e (consumer o) u t ∧ Keeps u t ∧
      o.bits 0 t = Clif.Sem.bmask (if Arm.ConditionHolds Cond.ne.bits u then 1#1 else 0#1) := by
  let b := Arm.ConditionHolds Cond.ne.bits u
  let m : BitVec 64 := Clif.Sem.bmask (if b then 1#1 else 0#1)
  cases o with
  | w128 =>
    let v := put 1 m u
    let t := put 0 m v
    have h := copy_high_steps {e with pc := e.pc+4} v
    rw [show xreg 1 v = m from put_same 1 m u] at h
    refine ⟨t, StepsOk.append (mask_steps e u 1) h, (put_keeps 1 m u).trans (put_keeps 0 m v), ?_⟩
    change (xreg 1 t ++ xreg 0 t) = Clif.Sem.bmask (w := 128) (if b then 1#1 else 0#1)
    rw [show xreg 1 t = xreg 1 v from put_other (q := 1) (by decide) m v,
      show xreg 1 v = m from put_same 1 m u, show xreg 0 t = m from put_same 0 m v]
    dsimp only [m]
    cases b <;> rfl
  | w8 | w16 | w32 | w64 =>
    refine ⟨put 0 m u, mask_steps e u 0, put_keeps 0 m u, ?_⟩
    all_goals simp only [Width.bits, show xreg 0 (put 0 m u) = m from put_same 0 m u]
    all_goals (change _ = Clif.Sem.bmask (if b then 1#1 else 0#1); dsimp only [m] <;> cases b <;> rfl)

private theorem codeSteps (e : Env) (s : Arm.ArmState) (i o : Width) :
    ∃ t, StepsOk e (code i o) s t ∧ Keeps s t ∧ o.read 0 t = value i o s := by
  obtain ⟨u, hu, hku, hc⟩ := cmpTruth_steps e s i
  obtain ⟨t, ht, hkt, hr⟩ := consumed {e with pc := e.pc + 4 * (cmpTruth i).length} u o
  refine ⟨t, StepsOk.append hu ht, hku.trans hkt, ?_⟩
  rw [hc] at hr
  have he : Clif.Sem.bmask (w := o.ty.width) (if Clif.Sem.truthy (i.bits 0 s) then 1#1 else 0#1) =
      Clif.Sem.bmask (i.bits 0 s) := by
    unfold Clif.Sem.bmask
    cases Clif.Sem.truthy (i.bits 0 s) <;> rfl
  exact congrArg (fun bits => (⟨o.ty, bits⟩ : Clif.Val)) (hr.trans he)

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (code source.input source.output ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (code a.input a.output ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, b, hb, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_bmask {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f [a.source.input.read 0 s] cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) ((code a.source.input a.source.output).length + 1) s
    Clif.runLoop env p (fuel + 2) cs = .returned [a.source.output.read 0 final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, valueEq⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (linesOk a.source.input a.source.output)
    (fun e => codeSteps e s a.source.input a.source.output)
    (good := fun t => a.source.output.read 0 t = value a.source.input a.source.output s)
    (fun t h => by rw [Width.read_pc]; exact h)
  rw [valueEq]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128Bmask
