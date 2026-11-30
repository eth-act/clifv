import FV.E2E.RegLevelFrame
import FV.Backend.Proof.RegallocFrame

namespace E2E.PreserveAll
open Backend Backend.Proof
set_option autoImplicit false

private abbrev push : Line := .ins (.stp Reg.fp Reg.lr (.spPreIndexed (-16)))
private abbrev setFP : Line := .ins (.mov true Reg.fp .sp)
private abbrev pop : Line := .ins (.ldp Reg.fp Reg.lr (.spPostIndexed 16))

private abbrev Known := Nat
private def incoming : Known := 2 ^ 0
private def copied (known : Known) (dst src : Nat) : Known :=
  if known.testBit src == known.testBit dst then known else known ^^^ (2 ^ dst)

private theorem copied_bit (known : Known) (dst src n : Nat) :
    (copied known dst src).testBit n = if n = dst then known.testBit src else known.testBit n := by
  by_cases e : n = dst
  · subst n
    cases hsrc : known.testBit src <;> cases hdst : known.testBit dst <;>
      simp [copied, hsrc, hdst, Nat.testBit_two_pow_self]
  · simp only [e, ↓reduceIte]
    unfold copied
    split
    · rfl
    · rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm e)]
      simp

private def argsKnown (known : Known) : Nat → Bool
  | 0 => true
  | n + 1 => known.testBit n && argsKnown known n

private theorem argsKnown_spec {known : Known} {arity : Nat} (ok : argsKnown known arity = true) :
    ∀ n < arity, known.testBit n = true := by
  induction arity with
  | zero => omega
  | succ arity ih =>
    obtain ⟨atLast, rest⟩ := Bool.and_eq_true_iff.mp ok
    intro n hn
    by_cases e : n = arity
    · simpa [e] using atLast
    · exact ih rest n (by omega)

/-- The checked body threads which registers hold the input, and consumes precisely one source
arity per `blr`. Labels occupy no bytes; no branches, trap marks or data are admitted. -/
private inductive Body : Known → List Nat → List Line → Prop where
  | done (known : Known) : Body known [] [pop, .ins .ret]
  | label {known calls ls} (l : Lbl) : Body known calls ls → Body known calls (.label l :: ls)
  | move {known calls ls dst src} : dst < 18 → src < 18 → Body (copied known dst src) calls ls →
      Body known calls (.ins (.mov true (.x dst) (.x src)) :: ls)
  | call {known calls ls arity target} : target < 18 → arity ≤ 8 → known.testBit target = true →
      (∀ n < arity, known.testBit n = true) → Body known calls ls →
      Body known (arity :: calls) (.ins (.blr (.x target)) :: ls)

private def checkBody (known : Known) (calls : List Nat) (ls : List Line) : Option (PLift (Body known calls ls)) :=
  match ls, calls with
  | .label l :: tail, calls => (checkBody known calls tail).map fun h => ⟨.label l h.down⟩
  | .ins (.mov true (.x dst) (.x src)) none :: tail, calls =>
      if h : dst < 18 ∧ src < 18 then
        (checkBody (copied known dst src) calls tail).map fun tail => ⟨.move h.1 h.2 tail.down⟩
      else none
  | .ins (.blr (.x target)) none :: tail, arity :: calls =>
      if h : target < 18 ∧ arity ≤ 8 ∧ known.testBit target = true ∧ argsKnown known arity = true then
        (checkBody known calls tail).map fun tail => ⟨.call h.1 h.2.1 h.2.2.1 (argsKnown_spec h.2.2.2) tail.down⟩
      else none
  | ls, [] => if h : ls = [pop, .ins .ret] then some ⟨h.symm ▸ Body.done known⟩ else none
  | _, _ => none
  termination_by ls.length

/-- A certificate for the actual function and its ordinary encoded layout. -/
structure Machine (calls : List Nat) (fa : FnAsm) where
  label : Lbl
  body : List Line
  lines : fa.lines.toList = .label label :: push :: setFP :: body
  checked : Body incoming calls body
  bin : FnBin
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = []

/-- Check the complete layout: one FP/LR frame record, checked straight-line calls, and return. -/
def checkMachine (calls : List Nat) (fa : FnAsm) : Option (Machine calls fa) :=
  match lines : fa.lines.toList with
  | .label l :: first :: second :: body => do
    if frame : first = push ∧ second = setFP then
      let checked ← checkBody incoming calls body
      match layout : fa.layout with
      | .ok bin =>
        if metadata : bin.relocs = [] ∧ bin.traps = [] then
          have shape : fa.lines.toList = .label l :: push :: setFP :: body := by
            rw [lines, frame.1, frame.2]
          some ⟨l, body, shape, checked.down, bin, layout, metadata.1, metadata.2⟩
        else none
      | .error _ => none
    else none
  | _ => none

/-- The caller's saved FP/LR bytes, starting at the SP after its frame setup. -/
def PrivateFrame (frame a : BitVec 64) : Prop :=
  ∃ k < 16, a = frame + BitVec.ofNat 64 k

/-- Ordinary source/Arm memory correspondence ignores only the private frame and non-memory
state fields. This does not require memory to be unchanged by a call. -/
def MemoryRel (frame : BitVec 64) (MR : Clif.Mem → Arm.ArmState → Prop) : Prop :=
  ∀ m s t, (∀ a, ¬ PrivateFrame frame a → t.mem a = s.mem a) → MR m s → MR m t

/-- Normal return of a void PreserveAll call. BLR uses x30 for its link, so the caller relies on
its frame record instead of treating x30 as a preserved input register. -/
structure HookReturn (frame : BitVec 64) (s t : Arm.ArmState) : Prop where
  pc : Arm.r .PC t = Arm.r .PC s + 4#64
  gpr : ∀ r : BitVec 5, r ≠ 30#5 → Arm.r (.GPR r) t = Arm.r (.GPR r) s
  vec : ∀ r : BitVec 5, Arm.r (.SFP r) t = Arm.r (.SFP r) s
  err : Arm.r .ERR t = Arm.r .ERR s
  program : t.program = s.program
  frameBytes : ∀ k < 16, t.mem (frame + BitVec.ofNat 64 k) = s.mem (frame + BitVec.ofNat 64 k)

/-- Each physical call must implement the ordinary external transition on the checked target and
arguments, return to its actual continuation with the ABI intact, and realize the external
world's memory outside the suspended caller's frame. -/
def CallBridge (X : ExtSem) (H : ArmHooks) (MR : Clif.Mem → Arm.ArmState → Prop)
    (frame addr : BitVec 64) (C : Nat → Clif.Mem → Clif.Mem → Prop) : Prop :=
  ∀ arity before after (target : Nat) (s : Arm.ArmState), C arity before after →
    target < 18 → arity ≤ 8 → xreg target s = addr → (∀ n < arity, xreg n s = addr) →
    spOf s = frame → Arm.CheckSPAlignment s → Arm.r .ERR s = .None → MR before s →
    HookReturn frame s (H.call none s) ∧
      ∃ world, X.call none (ofX addr :: List.replicate arity (ofX addr)) s = some ([], world) ∧
        MR after world ∧ ∀ a, ¬ PrivateFrame frame a → (H.call none s).mem a = world.mem a

/-- An ordered chain of normal external transitions, independently of the instruction count. -/
def CallChain (C : Nat → Clif.Mem → Clif.Mem → Prop) : List Nat → Clif.Mem → Clif.Mem → Prop
  | [], before, after => before = after
  | arity :: calls, before, after => ∃ next, C arity before next ∧ CallChain C calls next after

private structure Code (fa : FnAsm) (fb : FnBin) (base : BitVec 64) where
  layout : fa.layout = .ok fb
  lm : Std.HashMap Lbl Nat
  labels : labelOffsets fa.lines = .ok lm
  fits : 4 * fb.words.size ≤ 2 ^ 64

private structure At (fa : FnAsm) (fb : FnBin) (base : BitVec 64) (j : Nat) (s : Arm.ArmState) : Prop where
  program : s.program = fb.program base
  pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j)
  err : Arm.r .ERR s = .None

private theorem At.advance {fa : FnAsm} {fb : FnBin} {base : BitVec 64} {j : Nat}
    {s t : Arm.ArmState} {ln : Line} (atLine : At fa fb base j s) (get : fa.lines.toList[j]? = some ln)
    (pc : Arm.r .PC t = Arm.r .PC s + BitVec.ofNat 64 ln.size)
    (program : t.program = s.program) (err : Arm.r .ERR t = Arm.r .ERR s) : At fa fb base (j + 1) t := by
  refine ⟨program.trans atLine.program, ?_, err.trans atLine.err⟩
  rw [pc, atLine.pc, lineOffset_succ _ _ _ get, add_ofNat_add]

private theorem Code.step {fa : FnAsm} {fb : FnBin} {base : BitVec 64} {X : ExtSem} {H : ArmHooks}
    {j : Nat} {s t : Arm.ArmState} {i : Insn} (code : Code fa fb base) (atLine : At fa fb base j s)
    (get : fa.lines.toList[j]? = some (.ins i)) (plain : i.hooked = false)
    (exec : ∀ env, ∃ a, i.toArmInst env = .ok a ∧ Arm.exec_inst a s = t) :
    ArmStepX X H fa s = t := by
  obtain ⟨a, ha, he⟩ := armStepX_ins (X := X) (H := H) code.layout code.labels code.fits get plain
    atLine.program atLine.pc atLine.err
  obtain ⟨b, hb, ht⟩ := exec ⟨lineOffset fa.lines.toList j, (code.lm[·]?)⟩
  rw [ha] at hb
  cases hb
  exact he.trans ht

private theorem Code.call {fa : FnAsm} {fb : FnBin} {base : BitVec 64} {X : ExtSem} {H : ArmHooks}
    {j : Nat} {s : Arm.ArmState} {r : Nat} (code : Code fa fb base) (atLine : At fa fb base j s)
    (get : fa.lines.toList[j]? = some (.ins (.blr (.x r)))) : ArmStepX X H fa s = H.call none s := by
  obtain ⟨_, _, _, word⟩ := FnAsm.layout_word code.layout code.labels get rfl
  have nonempty : fb.words.toList ≠ [] := by
    intro empty
    have : fb.words.size = 0 := by simpa using congrArg List.length empty
    simp [this] at word
  have found : insnAt fa (progBase s) (Arm.r .PC s) = some (.blr (.x r)) := by
    rw [progBase_eq (by rw [atLine.program]; rfl) nonempty, atLine.pc]
    apply insnAt_line _ get
    rw [layout_sum code.layout]
    exact code.fits
  simp only [ArmStepX, found]

private theorem execMove (env : Env) {dst src : Nat} (hd : dst < 18) (hs : src < 18) (s : Arm.ArmState) :
    ∃ a, Insn.toArmInst env (.mov true (.x dst) (.x src)) = .ok a ∧
      Arm.exec_inst a s = Arm.w (.GPR (rnum dst)) (xreg src s) (Arm.w .PC (Arm.r .PC s + 4#64) s) := by
  let fields : Arm.Logical_shifted_reg_cls := {
    sf := 1#1, opc := 1#2, shift := 0#2, N := 0#1, Rm := rnum src, imm6 := 0#6, Rn := 31#5, Rd := rnum dst }
  refine ⟨.DPR (.Logical_shifted_reg fields), ?_, ?_⟩
  · simp [Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, Reg.encZR, show dst ≤ 30 by omega,
      show src ≤ 30 by omega, rnum, b1, fields]
  · simp [Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg, Arm.DPR.exec_logical_shifted_reg_op,
      Arm.DPR.decode_op, Arm.read_gpr_zr, Arm.write_gpr_zr, Arm.read_gpr, Arm.write_gpr,
      show BitVec.ofNat 5 dst ≠ 31#5 from rnum_ne31 (by omega),
      show BitVec.ofNat 5 src ≠ 31#5 from rnum_ne31 (by omega),
      Arm.decode_shift, Arm.shift_reg, Arm.read_pc, Arm.write_pc, xreg, rnum, fields]

private theorem nextDrop {L ls : List Line} {ln : Line} {j : Nat} (h : L.drop j = ln :: ls) :
    L[j]? = some ln ∧ L.drop (j + 1) = ls := by
  constructor
  · have e := congrArg (fun xs : List Line => xs[0]?) h
    change (L.drop j)[0]? = (ln :: ls)[0]? at e
    simpa [List.getElem?_drop] using e
  · rw [← List.drop_drop, h]; rfl

private structure Live (entry s : Arm.ArmState) : Prop where
  sp : spOf s = spOf entry - 16#64
  savedX : ∀ n, 19 ≤ n → n < 29 → xreg n s = xreg n entry
  savedV : ∀ r : BitVec 5, Arm.r (.SFP r) s = Arm.r (.SFP r) entry
  record : Arm.read_mem_bytes 16 (spOf entry - 16#64) s = xreg 30 entry ++ xreg 29 entry

private def Holds (known : Known) (addr : BitVec 64) (s : Arm.ArmState) : Prop :=
  ∀ n < 18, known.testBit n = true → xreg n s = addr

private theorem gpr_ne {a b : Nat} (ha : a < 32) (hb : b < 32) (ne : a ≠ b) :
    Arm.StateField.GPR (rnum a) ≠ .GPR (rnum b) := fun h => rnum_ne ha hb ne (Arm.StateField.GPR.inj h)

private theorem Live.aligned {entry s : Arm.ArmState} (live : Live entry s)
    (align : (spOf entry).toNat % 16 = 0) : Arm.CheckSPAlignment s :=
  checkSP_of (by rw [live.sp]; exact aligned_sub align (n := 16) (by decide) (by decide))

private theorem Live.afterCall {entry s t : Arm.ArmState} (live : Live entry s)
    (hook : HookReturn (spOf entry - 16#64) s t) : Live entry t := by
  refine ⟨(hook.gpr 31#5 (by decide)).trans live.sp, ?_, fun r => (hook.vec r).trans (live.savedV r), ?_⟩
  · intro n lo hi
    exact (hook.gpr (rnum n) (rnum_ne (by omega) (by decide) (by omega))).trans (live.savedX n lo hi)
  · exact (read_mem_bytes_congr 16 _ hook.frameBytes).trans live.record

private theorem Body.run {fa : FnAsm} {fb : FnBin} {base ra : BitVec 64} {X : ExtSem} {H : ArmHooks}
    {entry : Arm.ArmState} {MR : Clif.Mem → Arm.ArmState → Prop} {C : Nat → Clif.Mem → Clif.Mem → Prop}
    (code : Code fa fb base) (abi : AbiEntry fb base ra entry)
    (memory : MemoryRel (spOf entry - 16#64) MR)
    (bridge : CallBridge X H MR (spOf entry - 16#64) (xreg 0 entry) C)
    {known : Known} {calls : List Nat} {ls : List Line} (body : Body known calls ls)
    {j : Nat} {s : Arm.ArmState} {before after : Clif.Mem} (trace : CallChain C calls before after)
    (drop : fa.lines.toList.drop j = ls) (atLine : At fa fb base j s) (live : Live entry s)
    (values : Holds known (xreg 0 entry) s) (related : MR before s) :
    ∃ n, ArmRet ra entry (runX (ArmStepX X H fa) n s) ∧ MR after (runX (ArmStepX X H fa) n s) := by
  induction body generalizing j s before with
  | done known =>
    change before = after at trace
    subst before
    obtain ⟨get, tail⟩ := nextDrop drop
    obtain ⟨ret, _⟩ := nextDrop tail
    let p := Arm.w .PC (Arm.r .PC s + 4#64) (Arm.w (.GPR 31#5) (spOf entry)
      (Arm.w (.GPR 30#5) (xreg 30 entry) (Arm.w (.GPR 29#5) (xreg 29 entry) s)))
    have stepP : ArmStepX X H fa s = p := code.step atLine get rfl fun env => by
      obtain ⟨a, ha, he⟩ := exec_ldp_fplr env s (live.aligned abi.spAligned)
      refine ⟨a, ha, ?_⟩
      rw [he, live.sp, live.record, BitVec.sub_add_cancel, BitVec.extractLsb'_append_eq_left,
        BitVec.extractLsb'_append_eq_right]
    have atRet : At fa fb base (j + 1) p := atLine.advance get
      (by simp [p, Line.size, Arm.r_of_w_same]) (by simp [p, Arm.w_program])
      (by simp [p, Arm.r_of_w_different])
    have lr : xreg 30 p = ra := by simp [p, xreg, Arm.r_of_w_same, Arm.r_of_w_different]; exact abi.lr
    have stepR : ArmStepX X H fa p = Arm.w .PC ra p := code.step atRet ret rfl fun env => by
      obtain ⟨a, ha, he⟩ := exec_ret env p
      exact ⟨a, ha, by rw [he, lr]⟩
    refine ⟨2, ?_, ?_⟩ <;> rw [show runX (ArmStepX X H fa) 2 s = Arm.w .PC ra p by
      simp only [runX, stepP, stepR]]
    · refine ⟨Arm.r_of_w_same, (Arm.r_of_w_different (by decide)).trans atRet.err, ?_, ?_, ?_⟩
      · simp [p, spv, spOf, Arm.r_of_w_same, Arm.r_of_w_different]
      · intro n hn
        simp only [calleeSavedX, List.mem_map, List.mem_range] at hn
        obtain ⟨q, hq, rfl⟩ := hn
        by_cases eq : q = 10
        · subst q; simp [p, xreg, Arm.r_of_w_same, Arm.r_of_w_different]
        · have distinct : ∀ k, k < 32 → 19 + q ≠ k → Arm.StateField.GPR (rnum (19 + q)) ≠ .GPR (rnum k) :=
            fun k hk h => gpr_ne (by omega) hk h
          change Arm.r (.GPR (rnum (19 + q))) (Arm.w .PC ra p) = xreg (19 + q) entry
          have epc : Arm.StateField.GPR (rnum (19 + q)) ≠ .PC := by simp
          have e31 : Arm.StateField.GPR (rnum (19 + q)) ≠ .GPR 31#5 := distinct 31 (by decide) (by omega)
          have e30 : Arm.StateField.GPR (rnum (19 + q)) ≠ .GPR 30#5 := distinct 30 (by decide) (by omega)
          have e29 : Arm.StateField.GPR (rnum (19 + q)) ≠ .GPR 29#5 := distinct 29 (by decide) (by omega)
          dsimp only [p]
          rw [Arm.r_of_w_different epc, Arm.r_of_w_different epc, Arm.r_of_w_different e31,
            Arm.r_of_w_different e30, Arm.r_of_w_different e29]
          exact live.savedX (19 + q) (by omega) (by omega)
      · intro n _ _
        simp only [p, Arm.r_of_w_different (by simp : Arm.StateField.SFP (BitVec.ofNat 5 n) ≠ .PC),
          Arm.r_of_w_different (by simp : Arm.StateField.SFP (BitVec.ofNat 5 n) ≠ .GPR 31#5),
          Arm.r_of_w_different (by simp : Arm.StateField.SFP (BitVec.ofNat 5 n) ≠ .GPR 30#5),
          Arm.r_of_w_different (by simp : Arm.StateField.SFP (BitVec.ofNat 5 n) ≠ .GPR 29#5), live.savedV]
    · exact memory _ _ _ (fun _ _ => by simp [p, Arm.ArmState.mem_w_eq_mem]) related
  | label l _ ih =>
    obtain ⟨get, tail⟩ := nextDrop drop
    exact ih trace tail (atLine.advance get (by simp [Line.size]) rfl rfl) live values related
  | @move known calls ls dst src hd hs body ih =>
    obtain ⟨get, tail⟩ := nextDrop drop
    let t := Arm.w (.GPR (rnum dst)) (xreg src s) (Arm.w .PC (Arm.r .PC s + 4#64) s)
    have step : ArmStepX X H fa s = t := code.step atLine get rfl fun env => execMove env hd hs s
    have keep {f : Arm.StateField} (hp : f ≠ .PC) (hr : f ≠ .GPR (rnum dst)) : Arm.r f t = Arm.r f s := by
      simp only [t, Arm.r_of_w_different hr, Arm.r_of_w_different hp]
    have atNext : At fa fb base (j + 1) t := atLine.advance get
      (by simp [t, Line.size, Arm.r_of_w_same, Arm.r_of_w_different])
      (by simp [t, Arm.w_program]) (keep (by simp) (by simp))
    have liveNext : Live entry t := by
      refine ⟨(keep (by decide) (gpr_ne (a := 31) (by decide) (by omega) (by omega))).trans live.sp,
        ?_, fun r => (keep (by simp) (by simp)).trans (live.savedV r), ?_⟩
      · intro n lo hi
        exact (keep (by simp) (gpr_ne (a := n) (by omega) (by omega) (by omega))).trans (live.savedX n lo hi)
      · exact (read_mem_bytes_congr 16 _ (fun _ _ => by simp [t, Arm.ArmState.mem_w_eq_mem])).trans live.record
    have valuesNext : Holds (copied known dst src) (xreg 0 entry) t := by
      intro n hn h
      by_cases e : n = dst
      · subst n
        change Arm.r (.GPR (rnum dst)) t = _
        rw [show Arm.r (.GPR (rnum dst)) t = xreg src s from Arm.r_of_w_same]
        exact values src hs (by simpa [copied_bit] using h)
      · exact (keep (by simp) (gpr_ne (a := n) (by omega) (by omega) e)).trans
          (values n hn (by simpa [copied_bit, e] using h))
    obtain ⟨n, hret, hmem⟩ := ih trace tail atNext liveNext valuesNext
      (memory _ _ _ (fun _ _ => by simp [t, Arm.ArmState.mem_w_eq_mem]) related)
    exact ⟨n + 1, by simpa only [runX, step] using hret, by simpa only [runX, step] using hmem⟩
  | @call known calls ls arity target ht h8 htarget hargs body ih =>
    obtain ⟨next, call, rest⟩ := trace
    obtain ⟨get, tail⟩ := nextDrop drop
    obtain ⟨hook, world, _, wmem, same⟩ := bridge arity before next target s call ht h8 (values _ ht htarget)
      (fun n hn => values n (by omega) (hargs n hn)) live.sp (live.aligned abi.spAligned) atLine.err related
    have step : ArmStepX X H fa s = H.call none s := code.call atLine get
    have atNext : At fa fb base (j + 1) (H.call none s) := atLine.advance get hook.pc hook.program hook.err
    obtain ⟨n, hret, hmem⟩ := ih rest tail atNext (live.afterCall hook)
      (fun r hr h => (hook.gpr (rnum r) (rnum_ne (by omega) (by decide) (by omega))).trans (values r hr h))
      (memory _ _ _ same wmem)
    exact ⟨n + 1, by simpa only [runX, step] using hret, by simpa only [runX, step] using hmem⟩

/-- Execute the checked actual encoding and ordinary call hooks, following the ordered trace.
The entry's FP/LR record is private; all other memory follows the external transitions. -/
theorem Machine.runChain {calls : List Nat} {fa : FnAsm} (machine : Machine calls fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState}
    {MR : Clif.Mem → Arm.ArmState → Prop} {before after : Clif.Mem} {C : Nat → Clif.Mem → Clif.Mem → Prop}
    (abi : AbiEntry machine.bin base ra s) (trace : CallChain C calls before after)
    (memory : MemoryRel (spOf s - 16#64) MR) (bridge : CallBridge X H MR (spOf s - 16#64) (xreg 0 s) C)
    (related : MR before s) :
    ∃ n, ArmRet ra s (runX (ArmStepX X H fa) n s) ∧ MR after (runX (ArmStepX X H fa) n s) := by
  obtain ⟨lm, hm⟩ := FnAsm.layout_labelOffsets machine.layout
  let code : Code fa machine.bin base := ⟨machine.layout, lm, hm, by have := abi.fits; omega⟩
  obtain ⟨u, hp, hsp, _, kept, hmem, saved, _⟩ :=
    prologue_ok_off ⟨0, (lm[·]?)⟩ (size := 0) (saves := []) (by decide) (by simp [SavesOk]) (by decide) s abi.spAligned
  change StepsOk ⟨0, (lm[·]?)⟩ [push, setFP] s u at hp
  have start : lineOffset fa.lines.toList 1 = 0 := by simp [machine.lines, lineOffset, Line.size]
  have run : iterN (ArmStepX X H fa) 2 s = u := by
    refine iterN_execLines (X := X) (H := H) code.layout code.labels code.fits [push, setFP] 1 s u
      ?_ ?_ abi.program ?_ abi.err ?_ ?_
    · intro k ln hk
      simpa only [machine.lines, Nat.add_comm 1, List.getElem?_cons_succ, List.cons_append, List.nil_append] using
        (List.getElem?_append_left (l₂ := machine.body) (List.getElem?_eq_some_iff.mp hk).1).trans hk
    · intro i t h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> cases h <;> rfl
    · simpa [start] using abi.pc
    · rw [start]; exact stepsOk_interOk hp abi.err
    · rw [start]; exact hp.exec
  have next : At fa machine.bin base 3 u := by
    refine ⟨hp.err.2.trans abi.program, ?_, hp.err.1.trans abi.err⟩
    rw [hp.pc, abi.pc]
    simp [machine.lines, lineOffset, Line.size]
  have live : Live s u := by
    refine ⟨by simpa using hsp, ?_, fun r => kept _ (by simp) (by simp) (by simp) (by simp) (by simp), saved⟩
    intro n lo hi
    exact kept _ (by simp) (gpr_ne (a := n) (by omega) (by decide) (by omega))
      (gpr_ne (a := n) (by omega) (by decide) (by omega)) (gpr_ne (a := n) (by omega) (by decide) (by omega))
      (gpr_ne (a := n) (by omega) (by decide) (by omega))
  have values : Holds incoming (xreg 0 s) u := by
    intro n _ h
    have e : n = 0 := by
      rw [incoming, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.symm
    subst n
    exact kept _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have zero : clobberBytes [] = 0 := rfl
  have relU : MR before u := memory _ _ _ (fun a outside => hmem a (fun k hk he =>
    outside ⟨k, by simpa [zero] using hk, by simpa [zero] using he⟩)) related
  obtain ⟨n, hret, hmr⟩ := machine.checked.run code abi memory bridge trace
    (j := 3) (by simp [machine.lines]) next live values relU
  have final : runX (ArmStepX X H fa) (n + 2) s = runX (ArmStepX X H fa) n u :=
    congrArg (runX (ArmStepX X H fa) n) run
  exact ⟨n + 2, final.symm ▸ hret, final.symm ▸ hmr⟩

end E2E.PreserveAll
