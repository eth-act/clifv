import FV.E2E.ProbeOffFinal
import FV.E2E.ProbeOffMemMachine
import FV.Opt.Proof.MidValMem
import FV.Clif.MemTrap

namespace Backend.ProbeOff
open Backend.Proof E2E

/-- One i64 load, one i64 store, or a store followed by a reload of the same bytes. The
operand IDs and slot displacement are extracted from the normalized source. -/
structure SlotSource where
  kind : SlotAccess
  slot : Clif.SlotId
  disp : Nat
  ptr : Clif.ValueId
  arg : Clif.ValueId := 0
  result : Clif.ValueId := 0
  reloadPtr : Clif.ValueId := 0

private def fl : Clif.MemFlags := { trapCode := none }
private def address (g : SlotSource) (d : Clif.ValueId) : Clif.Stmt :=
  ⟨[d], .stackAddr .i64 g.slot g.disp⟩
private def load (g : SlotSource) (p : Clif.ValueId) : Clif.Stmt :=
  ⟨[g.result], .load .load .i64 fl p 0⟩
private def store (g : SlotSource) : Clif.Stmt :=
  ⟨[], .store .store .i64 fl g.arg g.ptr 0⟩

private def SlotSource.body (g : SlotSource) : List Clif.Stmt :=
  address g g.ptr :: match g.kind with
    | .load => [load g g.ptr]
    | .store => [store g]
    | .roundTrip => [store g, address g g.reloadPtr, load g g.reloadPtr]
private def SlotSource.params (g : SlotSource) : List (Clif.ValueId × Clif.Ty) :=
  if g.kind.writes then [(g.arg, .i64)] else []
private def SlotSource.rets (g : SlotSource) : List Clif.ValueId :=
  if g.kind.returns then [g.result] else []
private def specParam : Clif.AbiParam := { ty := .i64 }
private def SlotSource.sigArgs (g : SlotSource) : List Clif.AbiParam :=
  if g.kind.writes then [specParam] else []
private def SlotSource.sigRets (g : SlotSource) : List Clif.AbiParam :=
  if g.kind.returns then [specParam] else []

private def candidate? (ptr : Clif.ValueId) (slot : Clif.SlotId) (disp : Nat) :
    List Clif.Stmt → Option SlotSource
  | [⟨[r], .load ..⟩] => some { kind := .load, ptr, slot, disp, result := r }
  | [⟨[], .store _ _ _ arg _ _⟩] =>
    some { kind := .store, ptr, slot, disp, arg }
  | [⟨[], .store _ _ _ arg _ _⟩, ⟨[ap], .stackAddr ..⟩, ⟨[r], .load ..⟩] =>
    some { kind := .roundTrip, ptr, slot, disp, arg, reloadPtr := ap, result := r }
  | _ => none

/-- Equality is checked against the reconstructed statements, not just their opcodes. -/
def memSource? (f : Clif.Function) : Option SlotSource := do
  let [b] := f.blocks | none
  let {results := [ptr], inst := .stackAddr .i64 slot disp} :: tail := b.body | none
  let candidate ← candidate? ptr slot disp.toNat tail
  if b.body = candidate.body ∧ b.term = .ret candidate.rets ∧ b.params = candidate.params ∧
      f.sig.params = candidate.sigArgs ∧ f.sig.returns = candidate.sigRets ∧
      (candidate.kind.writes = true → candidate.ptr ≠ candidate.arg)
    then some candidate else none

theorem memSource_spec {f : Clif.Function} {g : SlotSource} (h : memSource? f = some g) :
    ∃ b, f.entry? = some b ∧ b.body = g.body ∧ b.term = .ret g.rets ∧ b.params = g.params ∧
      f.sig.params = g.sigArgs ∧ f.sig.returns = g.sigRets ∧ (g.kind.writes = true → g.ptr ≠ g.arg) := by
  unfold memSource? at h
  split at h
  · rename_i b hb
    split at h
    · rename_i ptr slot disp tail _
      cases hx : candidate? ptr slot disp.toNat tail with
      | none => simp [hx] at h
      | some cand =>
        simp only [hx, bind, Option.bind] at h
        split at h
        · rename_i hg
          cases Option.some.inj h
          exact ⟨b, by simp [Clif.Function.entry?, hb], hg⟩
        · cases h
    · cases h
  · cases h

private theorem first_arg_loc {sig : Clif.Signature} (h : sig.params = [specParam]) :
    locsOf sig = [.reg (.x 0)] := by
  cases sig
  cases h
  rfl

/-- A checked writer has exactly one normal i64 argument, supplied in x0. -/
theorem source_word_at {f : Clif.Function} {g : SlotSource} (hg : memSource? f = some g)
    {cs : Clif.State} {args : List Clif.Val} {s : Arm.ArmState}
    (hentry : ClifEntry f args cs) (harg : ArgsIn f.sig args s)
    (hw : g.kind.writes = true) : args = [⟨.i64, xreg 0 s⟩] := by
  obtain ⟨_, _, _, _, _, hps, _, _⟩ := memSource_spec hg
  rw [SlotSource.sigArgs, ite_eq_left hw] at hps
  have hty := hentry.sig
  rw [hps] at hty
  cases args with
  | nil => simp at hty
  | cons v vs =>
    cases vs with
    | cons _ _ => simp at hty
    | nil =>
      rcases v with ⟨ty, bits⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, specParam] at hty
      cases hty
      have h := harg (.reg (.x 0)) ⟨.i64, bits⟩ (by rw [first_arg_loc hps]; simp)
      have hx : XHolds ⟨.i64, bits⟩ (xreg 0 s) := h
      rw [XHolds_iff (v := ⟨.i64, bits⟩) (show 64 ≤ 64 from Nat.le_refl 64)] at hx
      change BitVec.setWidth 64 (xreg 0 s) = bits at hx
      rw [BitVec.setWidth_eq] at hx
      cases hx
      rfl

/-- The source's frame-local data effects, before its stack allocations are freed. -/
def SourceEffect (g : SlotSource) (a : Nat) (m : Clif.Mem) (x : BitVec 64) : Clif.Outcome → Prop
  | .returned vals cm =>
    match g.kind with
    | .load => ∃ raw : BitVec 64, m.load fl a 8 64 = .ok raw ∧ vals = [⟨.i64, raw⟩] ∧
        ∃ slots, cm = (m.free slots).leave
    | .store => ∃ m', m.store fl a 8 x = .ok m' ∧ vals = [] ∧
        ∃ slots, cm = (m'.free slots).leave
    | .roundTrip => ∃ m', m.store fl a 8 x = .ok m' ∧ vals = [⟨.i64, x⟩] ∧
        ∃ slots, cm = (m'.free slots).leave
  | .trapped _ => False
  | .stuck _ | .outOfFuel => True

private theorem reload_word {m m' : Clif.Mem} {A : Nat} {x : BitVec 64}
    (hs : m.store fl A 8 x = .ok m') : m'.load fl A 8 64 = .ok x := by
  unfold Clif.Mem.store at hs
  obtain ⟨_, hvalid, hs⟩ := res_bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := res_bind_eq_ok hs
  have hv := checkAccess_ok hvalid
  change Clif.Res.ok (m.writeBits false A 8 x) = .ok m' at hs
  cases hs
  have hr : (m.writeBits false A 8 x).readBits false A 8 64 = some x := by
    simpa only [Nat.reduceMul, BitVec.setWidth_eq] using Clif.Mem.readBits_writeBits m false A 8 x
  simp [Clif.Mem.load, Clif.Mem.checkAccess, hr, Clif.Mem.writeBits_valid, fl, hv,
    bind, Clif.Res.bind, Clif.Res.ofOption]

private def set (s : Clif.State) (rest : List Clif.Stmt) (x : Clif.ValueId) (v : Clif.Val) : Clif.State :=
  { s with frame := { s.frame with regs := s.frame.regs.set x v, body := rest } }
private def advance (s : Clif.State) (rest : List Clif.Stmt) (m : Clif.Mem) : Clif.State :=
  { s with frame := { s.frame with body := rest }, mem := m }

private theorem address_step {env p s g d rest} {base : Nat}
    (hbody : s.frame.body = address g d :: rest) (hs : s.frame.slots.lookup g.slot = some base) :
    Clif.step env p s = .next (set s rest d (Clif.Val.ofInt .i64 ((base : Int) + g.disp))) := by
  simp [Clif.step, hbody, address, Clif.evalInst, hs, Clif.Res.ofOption, bind, Clif.Res.bind,
    Clif.continueWith, Clif.Regs.setMany, set]

private theorem address_stuck {env p s g d rest}
    (hbody : s.frame.body = address g d :: rest) (hs : s.frame.slots.lookup g.slot = none) :
    ∃ msg, Clif.step env p s = .stuck msg := by
  simp [Clif.step, hbody, address, Clif.evalInst, hs, Clif.Res.ofOption, bind, Clif.Res.bind]

private theorem address_value {addr : Nat} (h : addr < 2 ^ 64) :
    Clif.effAddr (Clif.Val.ofInt .i64 addr) 0 = addr := by
  simp [Clif.effAddr, Clif.Val.ofInt, Clif.Val.toNat, Clif.Ty.width, BitVec.ofInt_natCast,
    Nat.mod_eq_of_lt h]
  omega

private theorem load_step {env p s g src rest} {A : Nat}
    (hbody : s.frame.body = load g src :: rest) (hp : s.frame.regs src = some (Clif.Val.ofInt .i64 A))
    (haddr : A < 2 ^ 64) :
    Clif.step env p s = (Clif.StepResult.ofRes (s.mem.load fl A 8 64) fun raw =>
        .next (set s rest g.result ⟨.i64, raw⟩)) := by
  simp [Clif.step, hbody, load, Clif.evalInst, Clif.Frame.get, hp, Clif.Res.ofOption,
    bind, Clif.Res.bind, Clif.Res.check, Clif.LoadOp.size, Clif.LoadOp.signed, Clif.Ty.bytes, Clif.Ty.width,
    address_value haddr]
  cases s.mem.load fl A 8 64 <;> simp [Clif.continueWith, Clif.Regs.setMany, set]

private theorem store_step {env p s g rest} {A : Nat} {x : BitVec 64}
    (hbody : s.frame.body = store g :: rest) (hp : s.frame.regs g.ptr = some (Clif.Val.ofInt .i64 A))
    (hx : s.frame.regs g.arg = some ⟨.i64, x⟩) (haddr : A < 2 ^ 64) :
    Clif.step env p s = (Clif.StepResult.ofRes (s.mem.store fl A 8 x) fun m => .next (advance s rest m)) := by
  simp [Clif.step, hbody, store, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, Clif.Val.as?,
    hx, hp, Clif.Res.ofOption, bind, Clif.Res.bind, Clif.Res.check, Clif.StoreOp.size, Clif.Ty.bytes, Clif.Ty.width,
    address_value haddr]
  cases s.mem.store fl A 8 x <;> simp [Clif.continueWith, Clif.Regs.setMany, advance]

private theorem ret_step {env p s} {rs : List Clif.ValueId} {vals : List Clif.Val}
    (hb : s.frame.body = []) (ht : s.frame.term = .ret rs) (hc : s.callers = [])
    (hg : s.frame.getMany rs = .ok vals)
    (hv : vals.map (·.ty) = Clif.AbiParam.tys s.frame.func.sig.returns) :
    Clif.step env p s = .done vals ((s.mem.free (s.frame.slots.map (·.2))).leave) := by
  simp [Clif.step, hb, Clif.stepTerm, ht, hg, Clif.returnValues, Clif.checkTys, hv, hc, Clif.Res.check]

private theorem source_return_store {env p s} {g : SlotSource} {A x m}
    (hk : g.kind = .store) (hb : s.frame.body = []) (ht : s.frame.term = .ret [])
    (hc : s.callers = []) (hv : Clif.AbiParam.tys s.frame.func.sig.returns = [])
    (hs : m.store fl A 8 x = .ok s.mem) (fuel : Nat) :
    SourceEffect g A m x (Clif.runLoop env p fuel s) := by
  cases fuel with
  | zero => trivial
  | succ n =>
    have hs' := ret_step (env := env) (p := p) hb ht hc (vals := []) rfl hv.symm
    rw [Clif.runLoop_succ, hs']
    simp only [SourceEffect, hk]
    exact ⟨s.mem, hs, trivial, _, rfl⟩

/-- Read-only source execution, shared by plain loads and the load phase of a round trip. -/
private theorem source_load {env p s g ptr} {A : Nat} (hb : s.frame.body = [load g ptr])
    (hp : s.frame.regs ptr = some (Clif.Val.ofInt .i64 A)) (ha : A < 2 ^ 64)
    (ht : s.frame.term = .ret [g.result]) (hc : s.callers = [])
    (hv : Clif.AbiParam.tys s.frame.func.sig.returns = [.i64])
    (P : Clif.Outcome → Prop) (hf : P .outOfFuel) (hs : ∀ msg, P (.stuck msg))
    (hr : ∀ r : BitVec 64, s.mem.load fl A 8 64 = .ok r →
      P (.returned [⟨.i64, r⟩] ((s.mem.free (s.frame.slots.map (·.2))).leave)))
    (fuel : Nat) : P (Clif.runLoop env p fuel s) := by
  cases fuel with
  | zero => exact hf
  | succ n =>
    rw [Clif.runLoop_succ, load_step hb hp ha]
    cases hl : s.mem.load fl A 8 64 with
    | stuck msg => exact hs _
    | trap c => exact False.elim (Clif.Mem.load_notrap rfl A 8 64 c hl)
    | ok r =>
      change P (Clif.runLoop env p n (set s [] g.result ⟨.i64, r⟩))
      cases n with
      | zero => exact hf
      | succ n =>
        have hrstep : Clif.step env p (set s [] g.result ⟨.i64, r⟩) =
            .done [⟨.i64, r⟩] ((s.mem.free (s.frame.slots.map (·.2))).leave) := by
          apply ret_step (s := set s [] g.result ⟨.i64, r⟩) rfl ht hc
          · simp [set, Clif.Frame.getMany, Clif.Frame.get, Clif.Res.ofOption, bind, Clif.Res.bind]
          · simpa [set, hv]
        rw [Clif.runLoop_succ, hrstep]
        exact hr _ hl

/-- Every normal source execution has the checked memory-leaf effect, and none traps. -/
theorem source_run {f : Clif.Function} {g : SlotSource} (hg : memSource? f = some g)
    {cs : Clif.State} {args : List Clif.Val} (hentry : ClifEntry f args cs)
    {env : Clif.Env} {p : Clif.Program} {A : Nat} {x : BitVec 64}
    (hslot : ∀ b, cs.frame.slots.lookup g.slot = some b → b + g.disp = A)
    (haddr : A < 2 ^ 64) (hx : g.kind.writes = true → args = [⟨.i64, x⟩]) (fuel : Nat) :
    SourceEffect g A cs.mem x (Clif.runLoop env p fuel cs) := by
  obtain ⟨b, hb, hbody, hterm, hparams, _, hrets, hd⟩ := memSource_spec hg
  obtain ⟨b', hb', hsbody, hsterm, _, hregs⟩ := hentry.entry
  rw [hb] at hb'; cases hb'
  rw [hbody] at hsbody
  rw [hterm] at hsterm
  cases fuel with
  | zero => trivial
  | succ n =>
    cases hs : cs.frame.slots.lookup g.slot with
    | none =>
      obtain ⟨msg, he⟩ := address_stuck hsbody hs
      rw [Clif.runLoop_succ, he]; trivial
    | some A₀ =>
      have hA := hslot A₀ hs
      have hA' : (A₀ : Int) + (g.disp : Int) = (A : Int) := by exact_mod_cast hA
      have h1 := address_step (env := env) (p := p) hsbody hs
      rw [hA'] at h1
      rw [Clif.runLoop_succ, h1]
      clear h1
      cases hk : g.kind with
      | load =>
        apply source_load rfl (Clif.Regs.set_same ..) haddr
        · simpa [set, SlotSource.rets, hk, SlotAccess.returns] using hsterm
        · exact hentry.callers
        · simp [set, hentry.func, hrets, SlotSource.sigRets, hk, SlotAccess.returns, Clif.AbiParam.tys, specParam]
        · trivial
        · intro _; trivial
        · intro r hr
          simp only [SourceEffect, hk]
          exact ⟨r, hr, rfl, _, rfl⟩
      | store | roundTrip =>
        have hkw : g.kind.writes = true := by simp [hk, SlotAccess.writes]
        rw [hparams, SlotSource.params, ite_eq_left hkw, hx hkw] at hregs
        have hx₀ : cs.frame.regs g.arg = some ⟨.i64, x⟩ := by
          have er := Option.some.inj hregs
          rw [← er]
          exact Clif.Regs.set_same ..
        have hx₁ : (cs.frame.regs.set g.ptr (Clif.Val.ofInt .i64 A)) g.arg = some ⟨.i64, x⟩ := by
          rw [Clif.Regs.set_other _ _ (Ne.symm (hd hkw)), hx₀]
        cases n with
        | zero => trivial
        | succ n =>
          change SourceEffect _ _ _ _ (Clif.runLoop env p (n + 1) (set cs _ _ _))
          rw [Clif.runLoop_succ, store_step rfl (Clif.Regs.set_same ..) hx₁ haddr]
          simp only [set]
          cases hm : cs.mem.store fl A 8 x with
          | stuck msg => trivial
          | trap c => exact False.elim (Clif.Mem.store_notrap rfl A 8 x c hm)
          | ok m' =>
            first
            | have isStore : g.kind = .store := hk
              change SourceEffect g A cs.mem x (Clif.runLoop env p n
                (advance (set cs [store g] g.ptr (Clif.Val.ofInt .i64 A)) [] m'))
              let sf := advance (set cs [store g] g.ptr (Clif.Val.ofInt .i64 A)) [] m'
              apply source_return_store (s := sf) isStore rfl ?_ hentry.callers ?_ hm
              · simpa [sf, advance, set, SlotSource.rets, hk, SlotAccess.returns] using hsterm
              · simp [sf, advance, set, hentry.func, hrets, SlotSource.sigRets, hk, SlotAccess.returns,
                  Clif.AbiParam.tys]
            | have isRoundTrip : g.kind = .roundTrip := hk
              let sf := advance (set cs [store g, address g g.reloadPtr, load g g.reloadPtr]
                    g.ptr (Clif.Val.ofInt .i64 A)) [address g g.reloadPtr, load g g.reloadPtr] m'
              change SourceEffect g A cs.mem x (Clif.runLoop env p n sf)
              cases n with
              | zero => trivial
              | succ n =>
                have he := address_step (env := env) (p := p) (s := sf) (g := g)
                  (d := g.reloadPtr) (rest := [load g g.reloadPtr]) rfl hs
                rw [hA'] at he
                rw [Clif.runLoop_succ, he]
                apply source_load rfl (Clif.Regs.set_same ..) haddr
                · simpa [sf, advance, set, SlotSource.rets, hk, SlotAccess.returns] using hsterm
                · exact hentry.callers
                · simp [sf, advance, set, hentry.func, hrets, SlotSource.sigRets, hk, SlotAccess.returns,
                    Clif.AbiParam.tys, specParam]
                · trivial
                · intro _; trivial
                · intro r hr
                  change m'.load fl A 8 64 = .ok r at hr
                  rw [reload_word hm] at hr
                  cases hr
                  simp only [SourceEffect, hk]
                  exact ⟨m', hm, trivial, _, rfl⟩

end Backend.ProbeOff
