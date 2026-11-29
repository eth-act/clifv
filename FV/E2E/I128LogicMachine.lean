import FV.E2E.I128LogicBits
import FV.E2E.RegLevelMachine
import FV.E2E.RegLevelPush

namespace E2E.I128Logic

open Backend Backend.Proof

private structure Logic where
  op : Bin
  complement : Bool

private def Logic.alu (op : Logic) : ALUOp :=
  match op.op, op.complement with
  | .and, false => .and
  | .and, true => .andNot
  | .or, false => .orr
  | .or, true => .orrNot
  | .xor, false => .eor
  | .xor, true => .eorNot

private def readLogic (op : ALUOp) : Option { l : Logic // l.alu = op } :=
  match op with
  | .and => some ⟨⟨.and, false⟩, rfl⟩
  | .andNot => some ⟨⟨.and, true⟩, rfl⟩
  | .orr => some ⟨⟨.or, false⟩, rfl⟩
  | .orrNot => some ⟨⟨.or, true⟩, rfl⟩
  | .eor => some ⟨⟨.xor, false⟩, rfl⟩
  | .eorNot => some ⟨⟨.xor, true⟩, rfl⟩
  | _ => none

private def Logic.eval (op : Logic) (a b : BitVec n) : BitVec n :=
  op.op.eval a (if op.complement then ~~~b else b)

private def Logic.symbol (op : Logic) (a b : Word) : Option Word :=
  Word.bin op.op a (if op.complement then b.compl else b)

private theorem holds_logic {s : Arm.ArmState} {a b z : Word} {x y : BitVec 64}
    (op : Logic) (hx : Holds s a x) (hy : Holds s b y) (h : op.symbol a b = some z) :
    Holds s z (op.eval x y) := by
  cases op with
  | mk op c =>
    cases c
    · exact hx.bin hy h
    · exact hx.bin hy.compl h

private inductive Unary where
  | move | reverse

private def Unary.insn (op : Unary) (d : Nat) (src : Reg) : Insn :=
  match op with
  | .move => .mov true (.x d) src
  | .reverse => .bitRR .rbit true (.x d) src

private def Unary.eval (op : Unary) (v : BitVec 64) : BitVec 64 :=
  match op with | .move => v | .reverse => v.reverse

private def Unary.symbol (op : Unary) (v : Word) : Word :=
  match op with | .move => v | .reverse => v.reverse

private abbrev Regs := Vector (Option Word) 32

private def initial : Regs := Vector.ofFn fun k : Fin 32 =>
  if h : k.val < 8 then some (input ⟨k.val, h⟩) else none

private def cell (r : Regs) (k : BitVec 5) : Option Word := r[k.toNat]'(k.isLt)

private def put (r : Regs) (d : BitVec 5) (v : Word) : Regs :=
  r.set d.toNat (some v) d.isLt

private def get (r : Regs) (k : BitVec 5) : Option Word :=
  if k = 31#5 then some ⟨0, false⟩ else cell r k

private def advanceUnary (r : Regs) (op : Unary) (d : Nat) (src : Reg) : Option Regs :=
  if d < 18 then do
    let n ← src.encZR.toOption
    let a ← get r n
    pure (put r (BitVec.ofNat 5 d) (op.symbol a))
  else none

private def advance (r : Regs) : Line → Option Regs
  | .ins (.aluRRR op true (.x d) rn rm) none =>
    if d < 18 then do
      let l ← readLogic op
      let n ← rn.encZR.toOption
      let m ← rm.encZR.toOption
      let a ← get r n
      let b ← get r m
      let z ← l.val.symbol a b
      pure (put r (BitVec.ofNat 5 d) z)
    else none
  | .ins (.mov true (.x d) src) none => advanceUnary r .move d src
  | .ins (.bitRR .rbit true (.x d) src) none => advanceUnary r .reverse d src
  | _ => none

private def symbolise (r : Regs) : List Line → Option Pair
  | [] => none
  | ln :: rest =>
    if ln = .ins .ret then
      if rest.isEmpty then do return ⟨← cell r 0, ← cell r 1⟩ else none
    else do
      let r' ← advance r ln
      symbolise r' rest

structure Machine (fa : FnAsm) where
  label : Option Lbl
  code : List Line
  result : Pair
  bin : FnBin
  offsets : Std.HashMap Lbl Nat
  layout : fa.layout = .ok bin
  labels : labelOffsets fa.lines = .ok offsets
  lines : fa.lines.toList = label.toList.map Line.label ++ code
  relocs : bin.relocs = []
  traps : bin.traps = []
  symbolic : symbolise initial code = some result

/-- Check the final instruction stream, including the layout consumed by the object writer. -/
def checkMachine (fa : FnAsm) : Option (Machine fa) :=
  let (l, code) := match fa.lines.toList with
    | .label l :: rest => (some l, rest)
    | rest => (none, rest)
  if hs : fa.lines.toList = l.toList.map Line.label ++ code then
    match he : symbolise initial code with
    | none => none
    | some result =>
      match hb : fa.layout, hl : labelOffsets fa.lines with
      | .ok bin, .ok labels =>
        if h : bin.relocs = [] ∧ bin.traps = [] then
          some ⟨l, code, result, bin, labels, hb, hl, hs, h.1, h.2, he⟩
        else none
      | _, _ => none
  else none

private def Agrees (entry : Arm.ArmState) (r : Regs) (s : Arm.ArmState) : Prop :=
  ∀ k t, cell r k = some t → Holds entry t (Arm.r (.GPR k) s)

private theorem agrees_initial (s : Arm.ArmState) : Agrees s initial s := by
  intro k t hk
  simp only [cell, initial, Vector.getElem_ofFn] at hk
  split at hk
  · rename_i h
    cases hk
    have he : BitVec.ofNat 5 k.toNat = k := by simp [BitVec.ofNat_toNat]
    have hv := input_holds s ⟨k.toNat, h⟩
    change Holds s _ (Arm.r (.GPR (BitVec.ofNat 5 k.toNat)) s) at hv
    rwa [he] at hv
  · cases hk

private theorem agrees_get {entry s : Arm.ArmState} {r : Regs} {k : BitVec 5} {t : Word}
    (h : Agrees entry r s) (hk : get r k = some t) : Holds entry t (Arm.read_gpr_zr 64 k s) := by
  by_cases e : k = 31#5
  · subst k
    simp [get] at hk
    subst t
    exact Holds.zero _ _
  · exact (by simpa [Arm.read_gpr_zr, Arm.read_gpr, e] using h k t (by simpa [get, e] using hk))

private theorem encOfToOption {a : Except String α} {b : α} (h : a.toOption = some b) : a = .ok b := by
  cases a <;> cases h <;> rfl

private theorem exec_logic (l : Logic) (env : Env) {d : Nat} (hd : d < 18) {rn rm : Reg}
    {n m : BitVec 5} (hn : rn.encZR = .ok n) (hm : rm.encZR = .ok m) (s : Arm.ArmState) :
    ∃ i, (Insn.aluRRR l.alu true (.x d) rn rm).toArmInst env = .ok i ∧
      Arm.exec_inst i s = Arm.w .PC (Arm.r .PC s + 4)
        (Arm.w (.GPR (BitVec.ofNat 5 d)) (l.eval (Arm.read_gpr_zr 64 n s) (Arm.read_gpr_zr 64 m s)) s) := by
  have dr : d ≤ 30 := by omega
  have nd : BitVec.ofNat 5 d ≠ 31#5 := by
    intro e
    have eq := congrArg BitVec.toNat e
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 32 by omega)] at eq
    omega
  have en (op : Bin) (c : Bool) :
      ((Logic.mk op c).alu.logic?).isSome := by cases op <;> cases c <;> decide
  rcases l with ⟨op, c⟩
  let fields := ((Logic.mk op c).alu.logic?).get (en op c)
  let i : Arm.Logical_shifted_reg_cls :=
    { sf := 1, opc := fields.1, shift := 0, N := fields.2,
      Rm := m, imm6 := 0, Rn := n, Rd := BitVec.ofNat 5 d }
  refine ⟨.DPR (.Logical_shifted_reg i), ?_, ?_⟩
  · have hd' : (Reg.x d).encZR = .ok (BitVec.ofNat 5 d) := by
      simp [Reg.encZR, dr, pure, Except.pure]
    cases op <;> cases c <;> simp [Insn.toArmInst, Insn.armFields, Logic.alu, ALUOp.addSub?,
      ALUOp.logic?, hd', bind, Except.bind, pure, Except.pure, hn, hm, i, fields] <;> rfl
  · change Arm.DPR.exec_logical_shifted_reg i s = _
    have shift (x : BitVec 64) : Arm.shift_reg x (Arm.decode_shift 0#2) 0#6 = x := by
      change x <<< (0 : Nat) = x
      simp
    have keep (v pc : BitVec 64) :
        Arm.w (.GPR (BitVec.ofNat 5 d)) v (Arm.w .PC pc s) =
          Arm.w .PC pc (Arm.w (.GPR (BitVec.ofNat 5 d)) v s) := Arm.w_of_w_commute (by simp)
    cases op <;> cases c <;> simp (config := {decide := true})
      [Arm.DPR.exec_logical_shifted_reg, i, fields, Logic.alu, ALUOp.logic?, Logic.eval, Bin.eval,
        shift, Arm.DPR.decode_op, Arm.DPR.exec_logical_shifted_reg_op, Arm.write_gpr_zr,
        Arm.write_gpr, Arm.write_pc, Arm.read_pc, nd, keep]

private theorem dest_encode {d : Nat} (hd : d < 18) :
    (Reg.x d).encZR = .ok (BitVec.ofNat 5 d) := by
  simp [Reg.encZR, show d ≤ 30 by omega, pure, Except.pure]

private theorem exec_unary (op : Unary) (env : Env) {d : Nat} (hd : d < 18) {src : Reg}
    {n : BitVec 5} (hn : src.encZR = .ok n) (s : Arm.ArmState) :
    ∃ i, (op.insn d src).toArmInst env = .ok i ∧
      Arm.exec_inst i s = Arm.w .PC (Arm.r .PC s + 4)
        (Arm.w (.GPR (BitVec.ofNat 5 d)) (op.eval (Arm.read_gpr_zr 64 n s)) s) := by
  have dest := dest_encode hd
  cases op
  · have ordinary : (src == .sp) = false := by
      cases src <;> first | rfl | cases hn
    obtain ⟨i, hi, hs⟩ := exec_logic ⟨.or, false⟩ env hd (rn := .xzr) rfl hn s
    have eq : (Insn.mov true (.x d) src).toArmInst env =
        (Insn.aluRRR .orr true (.x d) .xzr src).toArmInst env := by
      have zero : Reg.xzr.encZR = .ok 31#5 := rfl
      simp [Insn.toArmInst, Insn.armFields, ordinary, dest, hn, zero, bind, Except.bind,
        pure, Except.pure, ALUOp.addSub?, ALUOp.logic?]
    refine ⟨i, eq.trans hi, ?_⟩
    simpa (config := {decide := true}) only [Logic.eval, Bin.eval, Unary.eval, Bool.false_eq_true,
      ite_false, Arm.read_gpr_zr, ne_eq, not_true_eq_false, BitVec.zero_or] using hs
  · let i : Arm.Data_processing_one_source_cls :=
      { sf := 1, S := 0, opcode2 := 0, opcode := 0, Rn := n, Rd := BitVec.ofNat 5 d }
    refine ⟨.DPR (.Data_processing_one_source i), ?_, ?_⟩
    · simp [Unary.insn, Insn.toArmInst, Insn.armFields, hn, dest, bind, Except.bind,
        pure, Except.pure, i] <;> rfl
    · have nd : BitVec.ofNat 5 d ≠ 31#5 := by
        intro he
        have eq := congrArg BitVec.toNat he
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 32 by omega)] at eq
        omega
      change Arm.DPR.exec_data_processing_one_source i s = _
      simp (config := {decide := true}) [i, Arm.DPR.exec_data_processing_one_source,
        Arm.DPR.exec_data_processing_rbit, Arm.write_gpr_zr, Arm.write_gpr, nd,
        Arm.read_pc, Arm.write_pc, Unary.eval]

/-- The emitted 64-bit RBIT reverses exactly the bits read from its register operand. -/
theorem exec_rbit_word (env : Env) {d : Nat} (hd : d < 18) {src : Reg}
    {n : BitVec 5} (hn : src.encZR = .ok n) (s : Arm.ArmState) :
    ∃ i, (Insn.bitRR .rbit true (.x d) src).toArmInst env = .ok i ∧
      Arm.exec_inst i s = Arm.w .PC (Arm.r .PC s + 4)
        (Arm.w (.GPR (BitVec.ofNat 5 d)) (Arm.read_gpr_zr 64 n s).reverse s) :=
  exec_unary .reverse env hd hn s

private def stepUpdate (d : BitVec 5) (v : BitVec 64) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR d) v s)

private theorem agrees_step {entry s : Arm.ArmState} {r : Regs} {a : Word} {d : BitVec 5}
    {v : BitVec 64} (h : Agrees entry r s) (ha : Holds entry a v) :
    Agrees entry (put r d a) (stepUpdate d v s) := by
  intro k t hk
  simp only [stepUpdate, r_gpr_w_pc, r_gpr_w_gpr]
  by_cases e : k = d
  · subst k
    simp [cell, put] at hk
    subst t
    simpa only [ite_true] using ha
  · have hd : d.toNat ≠ k.toNat := fun eq => e (BitVec.toNat_inj.mp eq.symm)
    simpa only [ite_eq_right e] using h k t (by simpa [cell, put, hd] using hk)

private def Untouched (f : Arm.StateField) : Prop :=
  ∀ d : BitVec 5, d.toNat < 18 → f ≠ .GPR d

private structure Keeps (s t : Arm.ArmState) : Prop where
  fields : ∀ f, f ≠ .PC → Untouched f → Arm.r f t = Arm.r f s
  mem : t.mem = s.mem
  program : t.program = s.program

private theorem Keeps.trans {s u t : Arm.ArmState} (a : Keeps s u) (b : Keeps u t) : Keeps s t :=
  ⟨fun f hp hg => (b.fields f hp hg).trans (a.fields f hp hg), b.mem.trans a.mem,
    b.program.trans a.program⟩

private theorem Keeps.writePc (s : Arm.ArmState) (pc : BitVec 64) : Keeps s (Arm.w .PC pc s) :=
  ⟨fun _ h _ => Arm.r_of_w_different h, Arm.ArmState.mem_w_eq_mem .., Arm.w_program ..⟩

private theorem keeps_step {d : BitVec 5} (hd : d.toNat < 18) (v : BitVec 64) (s : Arm.ArmState) :
    Keeps s (stepUpdate d v s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hp hf
    unfold stepUpdate
    rw [Arm.r_of_w_different hp, Arm.r_of_w_different (hf d hd)]
  · simp only [stepUpdate, Arm.ArmState.mem_w_eq_mem]
  · simp only [stepUpdate, Arm.w_program]

private theorem retStep {fa : FnAsm} (a : Machine fa)
    {X : ExtSem} {H : ArmHooks} {base : BitVec 64} {s : Arm.ArmState} {j : Nat}
    (fit : 4 * a.bin.words.size ≤ 2 ^ 64) (line : fa.lines.toList[j]? = some (.ins .ret))
    (prog : s.program = a.bin.program base)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (err : Arm.r .ERR s = .None) :
    ArmStepX X H fa s = Arm.w .PC (xreg 30 s) s := by
  obtain ⟨i, hi, hs⟩ := armStepX_ins (X := X) (H := H) a.layout a.labels fit line rfl prog pc err
  obtain ⟨i', he, he'⟩ := exec_ret ⟨lineOffset fa.lines.toList j, (a.offsets[·]?)⟩ s
  rw [hi] at he
  cases he
  exact hs.trans he'

private theorem advanceUnary_sound {fa : FnAsm} (a : Machine fa)
    {X : ExtSem} {H : ArmHooks} {base : BitVec 64} {s entry : Arm.ArmState} {j : Nat}
    (fit : 4 * a.bin.words.size ≤ 2 ^ 64) (op : Unary) (d : Nat) (src : Reg)
    (line : fa.lines.toList[j]? = some (.ins (op.insn d src)))
    (prog : s.program = a.bin.program base)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (err : Arm.r .ERR s = .None) {r r' : Regs} (hs : Agrees entry r s)
    (h : advanceUnary r op d src = some r') :
    let u := ArmStepX X H fa s
    Keeps s u ∧ Agrees entry r' u ∧ Arm.r .PC u = Arm.r .PC s + 4 := by
  by_cases hd : d < 18
  · simp only [advanceUnary, hd, ite_true, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨n, hn, w, hw, rfl⟩ := h
    have bound : (BitVec.ofNat 5 d).toNat < 18 := by
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 32 by omega)] using hd
    obtain ⟨i, hi, run⟩ :=
      armStepX_ins (X := X) (H := H) a.layout a.labels fit line (by cases op <;> rfl) prog pc err
    obtain ⟨i', hi', step⟩ :=
      exec_unary op ⟨lineOffset fa.lines.toList j, (a.offsets[·]?)⟩ hd (encOfToOption hn) s
    rw [hi] at hi'
    cases hi'
    have hv : Holds entry (op.symbol w) (op.eval (Arm.read_gpr_zr 64 n s)) := by
      cases op
      · exact agrees_get hs hw
      · exact (agrees_get hs hw).reverse
    dsimp only
    rw [run, step]
    exact ⟨keeps_step bound _ s, agrees_step hs hv, Arm.r_of_w_same⟩
  · simp [advanceUnary, hd] at h

private theorem advance_sound {fa : FnAsm} (a : Machine fa)
    {X : ExtSem} {H : ArmHooks} {base : BitVec 64} {s entry : Arm.ArmState} {j : Nat}
    (fit : 4 * a.bin.words.size ≤ 2 ^ 64) {ln : Line} (line : fa.lines.toList[j]? = some ln)
    (prog : s.program = a.bin.program base)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (err : Arm.r .ERR s = .None) {r r' : Regs} (hs : Agrees entry r s)
    (h : advance r ln = some r') :
    let u := ArmStepX X H fa s
    Keeps s u ∧ Agrees entry r' u ∧ Arm.r .PC u = Arm.r .PC s + 4 ∧ ln.size = 4 := by
  cases ln with
  | ins i t =>
    cases t with
    | some t =>
      cases i <;> try contradiction
      case aluRRR op size rd rn rm => cases size <;> cases rd <;> cases h
      case mov size rd src => cases size <;> cases rd <;> cases h
      case bitRR op size rd src => cases op <;> cases size <;> cases rd <;> cases h
    | none =>
      cases i <;> try contradiction
      case aluRRR op size rd rn rm =>
        cases size <;> cases rd <;> try contradiction
        case true.x d =>
          by_cases hd : d < 18
          · simp only [advance, hd, ite_true, bind, Option.bind_eq_some_iff, pure,
              Option.some.injEq] at h
            obtain ⟨logic, _, n, hn, m, hm, x, hx, y, hy, z, hz, rfl⟩ := h
            have bound : (BitVec.ofNat 5 d).toNat < 18 := by
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 32 by omega)] using hd
            obtain ⟨i, hi, run⟩ :=
              armStepX_ins (X := X) (H := H) a.layout a.labels fit line rfl prog pc err
            obtain ⟨i', hi', step⟩ :=
              exec_logic logic.val ⟨lineOffset fa.lines.toList j, (a.offsets[·]?)⟩ hd
                (encOfToOption hn) (encOfToOption hm) s
            rw [logic.property, hi] at hi'
            cases hi'
            dsimp only
            rw [run, step]
            exact ⟨keeps_step bound _ s, agrees_step hs
              (holds_logic logic.val (agrees_get hs hx) (agrees_get hs hy) hz), Arm.r_of_w_same, rfl⟩
          · simp [advance, hd] at h
      case mov size rd src =>
        cases size <;> cases rd <;> try contradiction
        case true.x d =>
          obtain ⟨keep, agree, step⟩ :=
            advanceUnary_sound (X := X) (H := H) a fit .move d src line prog pc err hs h
          exact ⟨keep, agree, step, rfl⟩
      case bitRR op size rd src =>
        cases op <;> cases size <;> cases rd <;> try contradiction
        case rbit.true.x d =>
          obtain ⟨keep, agree, step⟩ :=
            advanceUnary_sound (X := X) (H := H) a fit .reverse d src line prog pc err hs h
          exact ⟨keep, agree, step, rfl⟩
  | word _ _ | data _ | label _ => cases h

private theorem keep_err {s u : Arm.ArmState} (h : Keeps s u) : Arm.r .ERR u = Arm.r .ERR s :=
  h.fields .ERR (by decide) (fun _ _ => by simp)

private theorem steps {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base : BitVec 64} {entry : Arm.ArmState} (fit : 4 * a.bin.words.size ≤ 2 ^ 64)
    (code : List Line) {before : List Line} (lines : fa.lines.toList = before ++ code)
    {r : Regs} {s : Arm.ArmState} (agree : Agrees entry r s)
    (prog : s.program = a.bin.program base) (err : Arm.r .ERR s = .None)
    (pc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList before.length))
    (h : symbolise r code = some a.result) :
    let final := runX (ArmStepX X H fa) code.length s
    Keeps s final ∧ Arm.r .PC final = xreg 30 s ∧
      a.result.Holds entry (xreg 1 final ++ xreg 0 final) := by
  induction code generalizing before s r with
  | nil => cases h
  | cons ln rest ih =>
    have atLine : fa.lines.toList[before.length]? = some ln := by
      rw [lines, List.getElem?_append_right (by omega)]
      simp
    by_cases ret : ln = .ins .ret
    · subst ln
      cases rest with
      | cons _ _ => simp [symbolise] at h
      | nil =>
        cases hl : cell r 0#5 with
        | none => simp [symbolise, hl] at h
        | some lo =>
          cases hh : cell r 1#5 with
          | none => simp [symbolise, hl, hh] at h
          | some hi =>
            have eq : (⟨lo, hi⟩ : Pair) = a.result := by simpa [symbolise, hl, hh] using h
            let t := ArmStepX X H fa s
            change Keeps s t ∧ Arm.r .PC t = xreg 30 s ∧
              a.result.Holds entry (xreg 1 t ++ xreg 0 t)
            dsimp only [t]
            rw [retStep (X := X) (H := H) a fit atLine prog pc err, ← eq]
            exact ⟨Keeps.writePc .., Arm.r_of_w_same, Pair.holds_append
              (by simpa only [xreg, r_gpr_w_pc] using agree _ _ hl)
              (by simpa only [xreg, r_gpr_w_pc] using agree _ _ hh)⟩
    · cases hstep : advance r ln with
      | none => simp [symbolise, ret, hstep] at h
      | some r' =>
        obtain ⟨hk, ha, hu, hsize⟩ :=
          advance_sound (X := X) (H := H) a fit atLine prog pc err agree hstep
        let u := ArmStepX X H fa s
        have lines' : fa.lines.toList = (before ++ [ln]) ++ rest := by simpa using lines
        have pc' : Arm.r .PC u = base + BitVec.ofNat 64
            (lineOffset fa.lines.toList (before ++ [ln]).length) := by
          rw [show (before ++ [ln]).length = before.length + 1 by simp,
            lineOffset_succ _ _ _ atLine, hsize, BitVec.ofNat_add]
          rw [hu, pc, BitVec.add_assoc]
          rfl
        obtain ⟨ok, exit, out⟩ := ih (before := before ++ [ln]) (s := u) (r := r') lines'
          ha (hk.program.trans prog) ((keep_err hk).trans err) pc'
          (by simpa [symbolise, ret, hstep] using h)
        have lr : xreg 30 u = xreg 30 s :=
          hk.fields _ (by decide) (fun d hd e => by
            have eq := congrArg BitVec.toNat (Arm.StateField.GPR.inj e)
            change 30 = d.toNat at eq
            omega)
        exact ⟨hk.trans ok, exit.trans lr, out⟩

/-- Run the checked emitted code. It refines the independently computed symbolic output
and does not change memory, the program, or callee-saved registers. -/
theorem Machine.run {fa : FnAsm} (a : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (entry : AbiEntry a.bin base ra s) :
    let final := runX (ArmStepX X H fa) a.code.length s
    ArmRet ra s final ∧ a.result.Holds s (xreg 1 final ++ xreg 0 final) ∧
      final.mem = s.mem ∧ final.program = s.program := by
  have fit : 4 * a.bin.words.size ≤ 2 ^ 64 := by have := entry.fits; omega
  have hpc : Arm.r .PC s = base + BitVec.ofNat 64
      (lineOffset fa.lines.toList (a.label.toList.map Line.label).length) := by
    rw [entry.pc, a.lines]
    cases a.label <;> simp [lineOffset, Line.size]
  obtain ⟨hk, hexit, hout⟩ := steps (X := X) (H := H) a fit a.code a.lines (agrees_initial s)
    entry.program entry.err hpc a.symbolic
  refine ⟨⟨hexit.trans entry.lr, (keep_err hk).trans entry.err, ?_, ?_, ?_⟩, hout,
    hk.mem, hk.program⟩
  · exact hk.fields _ (by decide) (fun d hd e => by
      have eq := congrArg BitVec.toNat (Arm.StateField.GPR.inj e)
      change 31 = d.toNat at eq
      omega)
  · intro n hn
    have h : 19 ≤ n ∧ n < 30 := by
      simp [calleeSavedX] at hn
      obtain ⟨i, hi, rfl⟩ := hn
      omega
    exact hk.fields _ (by simp) (fun d hd e => by
      have eq := congrArg BitVec.toNat (Arm.StateField.GPR.inj e)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 32 by omega)] at eq
      omega)
  · intro n _ _
    exact congrArg (BitVec.setWidth 64) (hk.fields _ (by simp) (fun _ _ => by simp))

end E2E.I128Logic
