import FV.Backend.IncomingArgSp
import FV.E2E.RegLevelOpReads
import FV.E2E.RegLevelSim

/-!
# SP-relative loads preserve the allocated instruction's execution (#959)

The address equality uses the actual prologue/body relation, not a separate caller assumption.
The checked rewrite only uses one-word encodings, so the Arm post-state agrees *including* PC,
scratch registers and memory. The virtual instruction and the allocation are unchanged.
-/

namespace Backend.IncomingArgSp
open Backend.Proof E2E

private theorem fp_eq (size : Nat) {entry s : Arm.ArmState}
    (hsp : spOf s = spv entry - BitVec.ofNat 64 (size + 16))
    (hfp : xreg 29 s = spv entry - 16#64) :
    xreg 29 s = spOf s + BitVec.ofNat 64 size := by
  rw [hsp, hfp, BitVec.ofNat_add]
  bv_omega

/-- The prologue leaves the frame pointer `frameSize` bytes above the body stack pointer. -/
theorem fp_eq_of_bodyEntry {af : AFunc} {entry s : Arm.ArmState} (hf : af.frame = true)
    (h : BodyEntry af entry s) : xreg 29 s = spOf s + BitVec.ofNat 64 af.frameSize := by
  apply fp_eq
  · change spv s = _
    simpa [frameDrop, hf] using h.sp
  · simpa [hf] using h.fp

/-- The register-level invariant keeps that relation throughout the body. -/
theorem fp_eq_of_stRel {R : RL} {s w : Arm.ArmState} {m : Loc → CV}
    (hf : R.af.frame = true) (h : StRel R s m w) :
    xreg 29 s = spOf s + BitVec.ofNat 64 R.af.frameSize := by
  exact fp_eq R.af.frameSize (by simpa [RL.spB, frameDrop, hf] using h.sp) (h.fp hf)

/-- The original and rewritten displacements name exactly the same address. -/
theorem addr_eq {s : Arm.ArmState} {size : Nat}
    (hf : xreg 29 s = spOf s + BitVec.ofNat 64 size) (ctx : FnCtx) (bytes : Nat) (off : Int) :
    (AMode.spOffset (size + off)).addr ctx bytes s = (AMode.fpOffset off).addr ctx bytes s := by
  change spOf s + BitVec.ofInt 64 ((size : Int) + off) = xreg 29 s + BitVec.ofInt 64 off
  rw [hf, BitVec.ofInt_add]
  simp [BitVec.add_assoc]

private theorem short_final (ctx : FnCtx) {base : Reg} (hb : BaseOk base)
    {off : Int} {bytes : Nat} (hp : 0 < bytes) (h : short off bytes = true) :
    ∃ m, memFinalize ctx (.regOffset base off) bytes = .ok ([], m) ∧ FinalAM bytes m ∧
      (∀ s, m.addr ctx bytes s = regX s base + BitVec.ofInt 64 off) := by
  cases h9 : simm9? off with
  | some o =>
    have he : o = off ∧ -256 ≤ o ∧ o ≤ 255 := by
      simp only [simm9?] at h9
      split at h9 <;> simp_all
    exact ⟨.unscaled base o, by simp [memFinalize, h9], ⟨hb, he.2.1, by omega⟩,
      fun _ => by simp [AMode.addr, he.1]⟩
  | none =>
    cases hu : uimm12Scaled? off bytes with
    | none => simp [short, h9, hu] at h
    | some k =>
      have hk : (k : Int) = off ∧ k % bytes = 0 ∧ k ≤ 4095 * bytes := by
        simp only [uimm12Scaled?] at hu
        split at hu
        · rename_i hc
          simp only [Option.some.injEq] at hu
          subst hu
          obtain ⟨h0, h1, h2⟩ := hc
          exact ⟨Int.toNat_of_nonneg h0, by simpa using h2, by omega⟩
        · cases hu
      refine ⟨.unsignedOffset base k, by simp [memFinalize, h9, hu], ⟨hb, hk.2.1, ?_⟩, ?_⟩
      · have hd := Nat.div_le_div_right (c := bytes) hk.2.2
        rw [Nat.mul_div_cancel _ hp] at hd
        omega
      · intro s
        simp only [AMode.addr]
        rw [← hk.1]
        rfl

/-- A one-word load whose encoding and machine effect agree with its allocated operation. -/
private structure SingleLoad (ctx : FnCtx) (env : Env) (i : MInst) (s t : Arm.ArmState) : Prop where
  lines : ∃ x trap,
    (∀ ps, i.lines ctx ps = .ok ([.ins x trap], ps)) ∧
    x.hooked = false ∧
    (∃ ai, x.toArmInst env = .ok ai ∧ Arm.exec_inst ai s = t) ∧
    (∀ env' ai, x.toArmInst env' = .ok ai → E2E.ExecBytes.MemReads ai s = i.accesses ctx s)
  pc : Arm.r .PC t = Arm.r .PC s + 4#64

private theorem SingleLoad.exec {ctx env i s t} (h : SingleLoad ctx env i s t) :
    execMInst ctx env i s = some t := by
  obtain ⟨x, trap, hl, _, ⟨ai, ha, ht⟩, _⟩ := h.lines
  have hex := execLines_one (i := x) (t := trap) ha (by rw [ht, h.pc])
  simpa only [execMInst, hl, ht] using hex

private theorem SingleLoad.convert {ctx env i j s t} (h : SingleLoad ctx env i s t)
    (hl : ∀ ps, j.lines ctx ps = i.lines ctx ps)
    (ha : j.accesses ctx s = i.accesses ctx s) : SingleLoad ctx env j s t := by
  obtain ⟨x, trap, hlines, hhook, hex, hr⟩ := h.lines
  exact ⟨⟨x, trap, fun ps => (hl ps).trans (hlines ps), hhook, hex,
    fun env ai e => (hr env ai e).trans ha.symm⟩, h.pc⟩

private theorem load_short (ctx : FnCtx) (env : Env) {op : LoadOp} (hop : op ≠ .fpuLoad128)
    {d : Nat} (hd : d ≤ 30) {base : Reg} (hb : BaseOk base) (off : Int) (fl : Clif.MemFlags)
    (h : short off op.bytes = true) (s : Arm.ArmState) (hal : Arm.CheckSPAlignment s) :
    SingleLoad ctx env (.load op (.x d) (.regOffset base off) fl) s
      (pcx s d (Arm.r .PC s + 4#64) (ldX op (regX s base + BitVec.ofInt 64 off) s)) := by
  obtain ⟨m, hm, hmode, haddr⟩ := short_final ctx hb (load_bytes_pos op) h
  obtain ⟨ai, hei, he⟩ := exec_load_line env ctx op hop d hd m hmode s (fun _ => hal)
  rw [haddr] at he
  exact ⟨⟨.load op (.x d) m, fl.trapCode,
    fun _ => by simp [MInst.lines, hm, bind, Except.bind, pure, Except.pure],
    rfl, ⟨ai, hei, he⟩,
    fun _ _ ha => by rw [memReads_load ctx hmode (fun h => (hop h).elim) ha s, haddr]; rfl⟩,
    Arm.r_of_w_same ..⟩

private theorem fpuLoad_short (ctx : FnCtx) (env : Env) {sz : ScalarSize} (hsz : FpSz sz)
    {d : Nat} (hd : d < 32) {base : Reg} (hb : BaseOk base) (off : Int) (fl : Clif.MemFlags)
    (h : short off sz.bytes = true) (s : Arm.ArmState) (hal : Arm.CheckSPAlignment s) :
    SingleLoad ctx env (.fpuLoad sz (.v d) (.regOffset base off) fl) s
      (fldPost s (Arm.r .PC s + 4#64) d (ldV sz (regX s base + BitVec.ofInt 64 off) s) none) := by
  have hp : 0 < sz.bytes := by rcases fpSz_bytes hsz with h4 | h8 <;> omega
  obtain ⟨m, hm, hmode, haddr⟩ := short_final ctx hb hp h
  obtain ⟨ai, hei, he⟩ := exec_fpuLoad_line env ctx sz hsz d hd m hmode s (fun _ => hal)
  rw [haddr] at he
  exact ⟨⟨.fpuLoad sz (.v d) m, fl.trapCode,
    fun _ => by simp [MInst.lines, hm, bind, Except.bind, pure, Except.pure],
    rfl, ⟨ai, hei, he⟩,
    fun _ _ ha => by rw [memReads_fpuLoad ctx hsz hmode ha s, haddr]; rfl⟩,
    Arm.r_of_w_same ..⟩

private theorem instr_cases (size : Nat) (i : MInst) : instr size i = i ∨
    (∃ op d off fl, i = .load op (.x d) (.fpOffset off) fl ∧
      instr size i = .load op (.x d) (.spOffset (size + off)) fl ∧
      d ≤ 30 ∧ op ≠ .fpuLoad128 ∧ shortIncoming size off op.bytes = true) ∨
    (∃ sz d off fl, i = .fpuLoad sz (.v d) (.fpOffset off) fl ∧
      instr size i = .fpuLoad sz (.v d) (.spOffset (size + off)) fl ∧
      d < 32 ∧ FpSz sz ∧ shortIncoming size off sz.bytes = true) := by
  cases i with
  | load op rd m fl =>
    cases rd <;> try exact .inl rfl
    case x d =>
      cases m <;> try exact .inl rfl
      case fpOffset off =>
        simp only [instr]
        split
        · rename_i h; exact .inr (.inl ⟨op, d, off, fl, rfl, rfl, h⟩)
        · exact .inl rfl
  | fpuLoad sz rd m fl =>
    cases rd <;> try exact .inl rfl
    case v d =>
      cases m <;> try exact .inl rfl
      case fpOffset off =>
        simp only [instr]
        split
        · rename_i h; exact .inr (.inr ⟨sz, d, off, fl, rfl, rfl, h⟩)
        · exact .inl rfl
  | _ => exact .inl rfl

private theorem instr_replacement (ctx : FnCtx) (env : Env) (i : MInst) {size : Nat} {s : Arm.ArmState}
    (hf : xreg 29 s = spOf s + BitVec.ofNat 64 size) (hal : Arm.CheckSPAlignment s) :
    instr size i = i ∨
      ((instr size i).accesses ctx s = i.accesses ctx s ∧
        ∃ t, SingleLoad ctx env i s t ∧ SingleLoad ctx env (instr size i) s t) := by
  rcases instr_cases size i with he | ⟨op, d, off, fl, rfl, he, hd, hop, hshort⟩ |
    ⟨sz, d, off, fl, rfl, he, hd, hsz, hshort⟩
  · exact .inl he
  · simp only [shortIncoming, Bool.and_eq_true] at hshort
    have ha := addr_eq hf ctx op.bytes off
    have h1 := load_short ctx env hop hd (base := .x 29) (by simp [BaseOk]) _ fl hshort.1.2 s hal
    have h2 := load_short ctx env hop hd (base := .sp) trivial _ fl hshort.2 s hal
    change regX s .sp + BitVec.ofInt 64 ((size : Int) + off) =
      regX s (.x 29) + BitVec.ofInt 64 off at ha
    rw [ha] at h2
    refine .inr ⟨by rw [he]; simp only [MInst.accesses]; exact congrArg (fun a => [(a, op.bytes)]) ha,
      _, h1.convert (fun _ => rfl) rfl, ?_⟩
    rw [he]
    exact h2.convert (fun _ => rfl) rfl
  · simp only [shortIncoming, Bool.and_eq_true] at hshort
    have ha := addr_eq hf ctx sz.bytes off
    have h1 := fpuLoad_short ctx env hsz hd (base := .x 29) (by simp [BaseOk]) _ fl hshort.1.2 s hal
    have h2 := fpuLoad_short ctx env hsz hd (base := .sp) trivial _ fl hshort.2 s hal
    change regX s .sp + BitVec.ofInt 64 ((size : Int) + off) =
      regX s (.x 29) + BitVec.ofInt 64 off at ha
    rw [ha] at h2
    refine .inr ⟨by rw [he]; simp only [MInst.accesses]; exact congrArg (fun a => [(a, sz.bytes)]) ha,
      _, h1.convert (fun _ => rfl) rfl, ?_⟩
    rw [he]
    exact h2.convert (fun _ => rfl) rfl

/-- No change to the memory access or to the complete Arm post-state at the same PC. -/
theorem instr_sound (ctx : FnCtx) (env : Env) (i : MInst) {size : Nat} {s : Arm.ArmState}
    (hf : xreg 29 s = spOf s + BitVec.ofNat 64 size) (hal : Arm.CheckSPAlignment s) :
    (instr size i).accesses ctx s = i.accesses ctx s ∧
      execMInst ctx env (instr size i) s = execMInst ctx env i s := by
  rcases instr_replacement ctx env i hf hal with he | ⟨hacc, _, h1, h2⟩
  · rw [he]; exact ⟨rfl, rfl⟩
  · exact ⟨hacc, h2.exec.trans h1.exec.symm⟩

/-- The two final encodings execute identically in the same state. This is independent of
the trap annotations and of the emitter-state witnesses (`p₀`, `p₁`). -/
theorem encoded_replacement {ctx : FnCtx} {env : Env} {s : Arm.ArmState} {size : Nat}
    {i : MInst} {x y : Insn} {tr₀ tr₁ : Option Clif.TrapCode} {p₀ p₁ : PState}
    (h₀ : i.lines ctx {} = .ok ([.ins x tr₀], p₀))
    (h₁ : (instr size i).lines ctx {} = .ok ([.ins y tr₁], p₁))
    (hne : x ≠ y) (hfp : xreg 29 s = spOf s + BitVec.ofNat 64 size) (hal : Arm.CheckSPAlignment s) :
    ∃ a b, x.toArmInst env = .ok a ∧ y.toArmInst env = .ok b ∧
      x.hooked = false ∧ y.hooked = false ∧ Arm.exec_inst a s = Arm.exec_inst b s := by
  rcases instr_replacement ctx env i hfp hal with he | ⟨_, _, ha, hb⟩
  · rw [he, h₀] at h₁
    simp only [Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, Line.ins.injEq] at h₁
    exact (hne h₁.1.1.1).elim
  obtain ⟨x', t₀, al, ax, ⟨a, ea, ra⟩, _⟩ := ha.lines
  obtain ⟨y', t₁, bl, bx, ⟨b, eb, rb⟩, _⟩ := hb.lines
  have e₀ := (al {}).symm.trans h₀
  have e₁ := (bl {}).symm.trans h₁
  simp only [Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, Line.ins.injEq] at e₀ e₁
  obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := e₀
  obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := e₁
  exact ⟨a, b, ea, eb, ax, bx, ra.trans rb.symm⟩

/-- For a rewritten load actually placed in the binary, a machine step fetches that load
and gives the original allocated operation's post-state. Its decoded reads are exactly the
original operation's accesses. `hj` is a placement fact about the rewritten artifact. -/
theorem step_of_placed_load {X : ExtSem} {H : ArmHooks} {fa : FnAsm} {fb : FnBin}
    {lm : Std.HashMap Lbl Nat} {base : BitVec 64} {s : Arm.ArmState} {size : Nat}
    (hfp : xreg 29 s = spOf s + BitVec.ofNat 64 size) (hal : Arm.CheckSPAlignment s)
    (hLayout : fa.layout = .ok fb) (hLabels : labelOffsets fa.lines = .ok lm)
    (hfit : 4 * fb.words.size ≤ 2 ^ 64) (hprog : s.program = fb.program base)
    (herr : Arm.r .ERR s = .None) (j : Nat)
    (hpc : Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (ctx : FnCtx) (i : MInst) (hc : instr size i ≠ i)
    {x : Insn} {trap : Option Clif.TrapCode}
    (hl : (instr size i).lines ctx {} = .ok ([.ins x trap], {}))
    (hj : fa.lines.toList[j]? = some (.ins x trap)) :
    execMInst ctx ⟨lineOffset fa.lines.toList j, (lm[·]?)⟩ i s = some (ArmStepX X H fa s) ∧
    ∀ env ai, x.toArmInst env = .ok ai → E2E.ExecBytes.MemReads ai s = i.accesses ctx s := by
  rcases instr_replacement ctx ⟨lineOffset fa.lines.toList j, (lm[·]?)⟩ i hfp hal with he |
    ⟨hacc, t, h1, h2⟩
  · exact (hc he).elim
  obtain ⟨x', tr', held, hx, ⟨ai, ha, ht⟩, hr⟩ := h2.lines
  have e := (held {}).symm.trans hl
  simp only [Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, Line.ins.injEq] at e
  obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := e
  obtain ⟨a, ha', hstep⟩ := armStepX_ins (X := X) (H := H) hLayout hLabels hfit hj hx hprog hpc herr
  have haa : a = ai := Except.ok.inj (ha'.symm.trans ha)
  subst a
  exact ⟨by rw [hstep, ht]; exact h1.exec, fun env a ha' => (hr env a ha').trans hacc⟩

/-- The proved body execution for any allocated operation also satisfies the exact operand
obligation after the incoming-argument rewrite (`realizes_op_coreX`'s operand premise). -/
theorem operandsSound_sp {R : RL} {s w : Arm.ArmState} {m : Loc → CV} (hst : StRel R s m w)
    {F FK : BitVec 64 → Prop} {P : MInst → Prop} {ctx : FnCtx} {env : Env}
    {sem : ISem CV Arm.ArmState} {i : MInst} {ctl : Ctl}
    (h : OperandsSoundCtlAtI F FK P (execMInst ctx env) sem i ctl s) :
    OperandsSoundCtlAtI F FK P
      (fun j u => execMInst ctx env (if R.af.frame then instr R.af.frameSize j else j) u) sem i ctl s := by
  intro c wh ops regs j v outs v' hops hc ha hp hw hal herr hsem
  obtain ⟨t, hex, hW, hK, hd, ho, hcl⟩ := h c wh ops regs j v outs v' hops hc ha hp hw hal herr hsem
  refine ⟨t, ?_, hW, hK, hd, ho, hcl⟩
  cases hf : R.af.frame with
  | false => simpa only [hf, Bool.false_eq_true, ite_false] using hex
  | true =>
    simpa only [hf, ↓reduceIte, (instr_sound ctx env j (fp_eq_of_stRel hf hst) hst.align).2] using hex

end Backend.IncomingArgSp
