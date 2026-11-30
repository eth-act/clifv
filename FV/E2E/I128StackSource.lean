import FV.E2E.I128StackPair
import FV.E2E.ProbeOffFinal

namespace E2E.I128Stack
open Backend Backend.Proof

inductive Action where
  | load | store | verify
  deriving DecidableEq, Repr

def Action.hasArg : Action → Bool
  | .load => false
  | _ => true

def Action.retType : Action → List Clif.AbiParam
  | .load => [{ ty := .i128 }]
  | .store => []
  | .verify => [{ ty := .i8 }]

def Action.args (act : Action) (x : BitVec 128) : List Clif.Val :=
  if act.hasArg then [⟨.i128, x⟩] else []

def notrapFlags : Clif.MemFlags := { trapCode := none }

structure Shape where
  act : Action
  slot : Clif.SlotId
  disp : Nat
  ptr : Clif.ValueId
  arg : Clif.ValueId := 0
  result : Clif.ValueId := 0
  ptr' : Clif.ValueId := 0
  loaded : Clif.ValueId := 0

private def address (g : Shape) (d : Clif.ValueId) : Clif.Stmt :=
  ⟨[d], .stackAddr .i64 g.slot g.disp⟩
private def readAt (d p : Clif.ValueId) : Clif.Stmt := ⟨[d], .load .load .i128 notrapFlags p 0⟩
private def writeAt (a p : Clif.ValueId) : Clif.Stmt := ⟨[], .store .store .i128 notrapFlags a p 0⟩
private def compareVals (d a b : Clif.ValueId) : Clif.Stmt := ⟨[d], .icmp .eq .i128 a b⟩

private def Shape.rest (g : Shape) : List Clif.Stmt :=
  match g.act with
  | .load => [readAt g.result g.ptr]
  | .store => [writeAt g.arg g.ptr]
  | .verify => [writeAt g.arg g.ptr, address g g.ptr', readAt g.loaded g.ptr', compareVals g.result g.arg g.loaded]
private def Shape.params (g : Shape) : List (Clif.ValueId × Clif.Ty) :=
  if g.act.hasArg then [(g.arg, .i128)] else []
private def Shape.returns (g : Shape) : List Clif.ValueId :=
  if g.act = .store then [] else [g.result]
private def Shape.paramTys (g : Shape) : List Clif.AbiParam :=
  if g.act.hasArg then [{ ty := .i128 }] else []

/-- The checked source describes originals, not scalarized legalizations. -/
structure Source (f : Clif.Function) where
  shape : Shape
  block : Clif.Block
  entry : f.entry? = some block
  body : block.body = address shape shape.ptr :: shape.rest
  params : block.params = shape.params
  term : block.term = .ret shape.returns
  sigParams : f.sig.params = shape.paramTys
  sigRets : f.sig.returns = shape.act.retType
  argFresh : shape.act.hasArg = true → shape.ptr ≠ shape.arg
  compareFresh : shape.act = .verify → shape.ptr' ≠ shape.arg ∧ shape.loaded ≠ shape.arg
  slotOff : Nat
  layout : (slotLayout f.slots).1.lookup shape.slot = some slotOff

def Source.offset {f : Clif.Function} (a : Source f) : Nat := a.slotOff + a.shape.disp

private def candidate (ptr : Clif.ValueId) (slot : Clif.SlotId) (disp : Nat) : List Clif.Stmt → Option Shape
  | [⟨[r], .load ..⟩] => some { act := .load, slot, disp, ptr, result := r }
  | [⟨[], .store _ _ _ a _ _⟩] => some { act := .store, slot, disp, ptr, arg := a }
  | [⟨[], .store _ _ _ a _ _⟩, ⟨[p], .stackAddr ..⟩, ⟨[v], .load ..⟩, ⟨[r], .icmp ..⟩] =>
      some { act := .verify, slot, disp, ptr, arg := a, result := r, ptr' := p, loaded := v }
  | _ => none

private def checkSourceWhere (accept : Shape → Nat → Nat → Bool)
    (f : Clif.Function) : Option (Source f) := do
  match hb : f.blocks with
  | [b] =>
    let { results := [ptr], inst := .stackAddr .i64 slot disp } :: rest := b.body | none
    let g ← candidate ptr slot disp.toNat rest
    let layout := slotLayout f.slots
    match ho : layout.1.lookup g.slot with
    | some so => do
      let off := so + g.disp
      guard (accept g off layout.2)
      if h : b.body = address g g.ptr :: g.rest ∧ b.params = g.params ∧ b.term = .ret g.returns ∧
          f.sig.params = g.paramTys ∧ f.sig.returns = g.act.retType ∧
          (g.act.hasArg = true → g.ptr ≠ g.arg) ∧
          (g.act = .verify → g.ptr' ≠ g.arg ∧ g.loaded ≠ g.arg) then
        some ⟨g, b, by simp [Clif.Function.entry?, hb], h.1, h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, so, ho⟩
      else none
    | none => none
  | _ => none

/-- Admit only a full pair footprint in the declared slot area. -/
def checkSource (f : Clif.Function) : Option (Source f) :=
  checkSourceWhere (fun _ off size => decide (off + 16 ≤ size ∧ off < 4096)) f

/-- A plain `notrap` access starts immediately beyond the whole slot area. This is
separate from normal-return admission; the final checker must establish source stuckness. -/
def checkPastSlots (f : Clif.Function) : Option (Source f) :=
  checkSourceWhere (fun g off size => decide (g.act ≠ .verify ∧ off = size ∧ off < 4096)) f

/-- Enough source execution to bind both the data result and its live memory to the pair. -/
def SourceEffect (act : Action) (a : Nat) (m : Clif.Mem) (x : BitVec 128) : Clif.Outcome → Prop
  | .returned vals cm =>
    match act with
    | .load => ∃ raw : BitVec 128, m.load notrapFlags a 16 128 = .ok raw ∧ vals = [⟨.i128, raw⟩] ∧
        ∃ slots, cm = (m.free slots).leave
    | .store => ∃ m', m.store notrapFlags a 16 x = .ok m' ∧ vals = [] ∧
        ∃ slots, cm = (m'.free slots).leave
    | .verify => ∃ m', m.store notrapFlags a 16 x = .ok m' ∧ vals = [⟨.i8, 1⟩] ∧
        ∃ slots, cm = (m'.free slots).leave
  | .trapped _ => False
  | .stuck _ | .outOfFuel => True

private def set (s : Clif.State) (r : List Clif.Stmt) (d : Clif.ValueId) (v : Clif.Val) : Clif.State :=
  {s with frame := {s.frame with regs := s.frame.regs.set d v, body := r}}
private def advance (s : Clif.State) (r : List Clif.Stmt) (m : Clif.Mem) : Clif.State :=
  {s with frame := {s.frame with body := r}, mem := m}
private def pval (a : Nat) : Clif.Val := Clif.Val.ofInt .i64 a

private theorem address_step {env p s g d rest} {a A : Nat}
    (hb : s.frame.body = address g d :: rest) (hs : s.frame.slots.lookup g.slot = some a)
    (ha : a + g.disp = A) : Clif.step env p s = .next (set s rest d (pval A)) := by
  have h : (a : Int) + g.disp = (A : Int) := by exact_mod_cast ha
  simp [Clif.step, hb, address, Clif.evalInst, hs, h, pval, Clif.Res.ofOption,
    bind, Clif.Res.bind, Clif.continueWith, Clif.Regs.setMany, set]

private theorem checked_address {addr : Nat} (h : addr < 2 ^ 64) : Clif.effAddr (pval addr) 0 = addr := by
  simp [Clif.effAddr, pval, Clif.Val.ofInt, Clif.Val.toNat, Clif.Ty.width, BitVec.ofInt_natCast,
    Nat.mod_eq_of_lt h]
  omega

private theorem load_step {env p s d r rest} {A : Nat} (ha : A < 2 ^ 64)
    (hb : s.frame.body = readAt d r :: rest) (hptr : s.frame.regs r = some (pval A)) :
    Clif.step env p s = Clif.StepResult.ofRes (s.mem.load notrapFlags A 16 128)
      (fun x => .next (set s rest d ⟨.i128, x⟩)) := by
  simp [Clif.step, hb, readAt, Clif.evalInst, Clif.Frame.get, hptr, Clif.Res.ofOption, bind, Clif.Res.bind,
    Clif.Res.check, Clif.LoadOp.size, Clif.LoadOp.signed, Clif.Ty.bytes, Clif.Ty.width, checked_address ha]
  cases s.mem.load notrapFlags A 16 128 <;> simp [Clif.continueWith, Clif.Regs.setMany, set]

private theorem store_step {env p s d r rest} {A : Nat} {x : BitVec 128} (ha : A < 2 ^ 64)
    (hb : s.frame.body = writeAt d r :: rest) (hptr : s.frame.regs r = some (pval A))
    (hx : s.frame.regs d = some ⟨.i128, x⟩) :
    Clif.step env p s = Clif.StepResult.ofRes (s.mem.store notrapFlags A 16 x) (fun m => .next (advance s rest m)) := by
  simp [Clif.step, hb, writeAt, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, Clif.Val.as?, hptr, hx,
    Clif.Res.ofOption, bind, Clif.Res.bind, Clif.Res.check, Clif.StoreOp.size, Clif.Ty.bytes, Clif.Ty.width,
    checked_address ha]
  cases s.mem.store notrapFlags A 16 x <;> simp [Clif.continueWith, Clif.Regs.setMany, advance]

private theorem cmp_step {env p s d ra rb} {x : BitVec 128}
    (hb : s.frame.body = [compareVals d ra rb])
    (ha : s.frame.regs ra = some ⟨.i128, x⟩) (hc : s.frame.regs rb = some ⟨.i128, x⟩) :
    Clif.step env p s = .next (set s [] d ⟨.i8, 1⟩) := by
  simp [Clif.step, hb, compareVals, Clif.evalInst, Clif.Frame.getAs, Clif.Val.as?, Clif.Frame.get, ha, hc,
    Clif.Res.ofOption, bind, Clif.Res.bind, Clif.Sem.icmp, Clif.Sem.bool8, Clif.Sem.intcc, Clif.continueWith,
    Clif.Regs.setMany, set]
  have hb : (if x = x then 1#8 else 0#8) = 1#8 := by simp
  exact congrArg (fun b : BitVec 8 => s.frame.regs.set d ⟨.i8, b⟩) hb

private theorem ret_step {env p s rs vals} (hb : s.frame.body = []) (ht : s.frame.term = .ret rs)
    (hc : s.callers = []) (hr : s.frame.getMany rs = .ok vals)
    (hv : vals.map (·.ty) = Clif.AbiParam.tys s.frame.func.sig.returns) :
    Clif.step env p s = .done vals ((s.mem.free (s.frame.slots.map (·.2))).leave) := by
  simp [Clif.step, hb, Clif.stepTerm, ht, hr, Clif.returnValues, Clif.checkTys, hv, hc, Clif.Res.check]

private theorem reload_pair {m m' : Clif.Mem} {A : Nat} {x : BitVec 128}
    (hs : m.store notrapFlags A 16 x = .ok m') : m'.load notrapFlags A 16 128 = .ok x := by
  unfold Clif.Mem.store at hs
  obtain ⟨_, hv, hs⟩ := res_bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := res_bind_eq_ok hs
  have h := checkAccess_ok hv
  change Clif.Res.ok (m.writeBits false A 16 x) = .ok m' at hs
  cases hs
  have hr : (m.writeBits false A 16 x).readBits false A 16 128 = some x := by
    simpa only [Nat.reduceMul, BitVec.setWidth_eq] using Clif.Mem.readBits_writeBits m false A 16 x
  simp [Clif.Mem.load, Clif.Mem.checkAccess, Clif.Mem.writeBits_valid, notrapFlags, hr, h,
    bind, Clif.Res.bind, Clif.Res.ofOption]

private theorem ret_single {env p s r} {v : Clif.Val} (hb : s.frame.body = [])
    (ht : s.frame.term = .ret [r]) (hc : s.callers = []) (hr : s.frame.regs r = some v)
    (hv : Clif.AbiParam.tys s.frame.func.sig.returns = [v.ty]) :
    Clif.step env p s = .done [v] ((s.mem.free (s.frame.slots.map (·.2))).leave) := by
  apply ret_step (s := s) (vals := [v]) hb ht hc ?_ hv.symm
  simp [Clif.Frame.getMany, Clif.Frame.get, Clif.Res.ofOption, hr, bind, Clif.Res.bind]

/-- Sound original-source execution for the three admitted native stack operations. -/
theorem Source.run {f : Clif.Function} (a : Source f) {env : Clif.Env} {p : Clif.Program}
    {s : Clif.State} {A : Nat} {x : BitVec 128} (he : ClifEntry f (a.shape.act.args x) s)
    (hslot : ∀ b, s.frame.slots.lookup a.shape.slot = some b → b + a.shape.disp = A)
    (ha : A < 2 ^ 64) (fuel : Nat) :
    SourceEffect a.shape.act A s.mem x (Clif.runLoop env p fuel s) := by
  let g := a.shape
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := he.entry
  rw [a.entry] at hb; cases hb
  rw [a.body] at hbody
  rw [a.term] at hterm
  have hrty : s.frame.func.sig.returns = g.act.retType := he.func ▸ a.sigRets
  change SourceEffect g.act A s.mem x _
  cases fuel with
  | zero => trivial
  | succ n =>
    cases hLookup : s.frame.slots.lookup g.slot with
    | none => simp [Clif.runLoop_succ, Clif.step, hbody, address, Clif.evalInst, hLookup, g,
        Clif.Res.ofOption, bind, Clif.Res.bind, SourceEffect]
    | some b =>
      rw [Clif.runLoop_succ, address_step hbody hLookup (hslot b hLookup)]
      let v := set s g.rest g.ptr (pval A)
      change SourceEffect g.act A s.mem x (Clif.runLoop env p n v)
      cases hk : g.act with
      | load =>
        cases n with
        | zero => trivial
        | succ n =>
          have hbr : v.frame.body = [readAt g.result g.ptr] := by simp [v, set, Shape.rest, hk]
          rw [Clif.runLoop_succ, load_step ha hbr (Clif.Regs.set_same ..)]
          change SourceEffect _ _ _ _ (match Clif.StepResult.ofRes (s.mem.load notrapFlags A 16 128) _ with
            | .next s' => Clif.runLoop env p n s' | .done vs m => .returned vs m | .trapped c => .trapped c | .stuck m => .stuck m)
          cases hld : s.mem.load notrapFlags A 16 128 with
          | stuck msg => trivial
          | trap c => exact False.elim (Clif.Mem.load_notrap rfl _ _ _ c hld)
          | ok raw =>
            let w := set v [] g.result ⟨.i128, raw⟩
            change SourceEffect _ _ _ _ (Clif.runLoop env p n w)
            cases n with
            | zero => trivial
            | succ n =>
              have ht : w.frame.term = .ret [g.result] := by
                simpa [w, v, set, Shape.returns, hk, g] using hterm
              have hty : Clif.AbiParam.tys w.frame.func.sig.returns = [.i128] := by
                simp [w, v, set, hrty, hk, Action.retType, Clif.AbiParam.tys]
              rw [Clif.runLoop_succ, ret_single (s := w) rfl ht he.callers (Clif.Regs.set_same ..) hty]
              simp only [SourceEffect, hk]
              exact ⟨raw, hld, rfl, _, rfl⟩
      | store | verify =>
        have harg : g.act.hasArg = true := by simp [hk, Action.hasArg]
        have hbarg : a.block.params = [(g.arg, .i128)] := by simpa [g, Shape.params, harg] using a.params
        have hargs : g.act.args x = [⟨.i128, x⟩] := by simp [Action.args, harg]
        rw [hbarg] at hregs
        change Clif.Regs.empty.setMany _ (g.act.args x) = _ at hregs
        rw [hargs] at hregs
        have hu : s.frame.regs g.arg = some ⟨.i128, x⟩ := by
          rw [← Option.some.inj hregs]; exact Clif.Regs.set_same ..
        have hv : v.frame.regs g.arg = some ⟨.i128, x⟩ := by
          change (s.frame.regs.set g.ptr (pval A)) g.arg = _
          rw [Clif.Regs.set_other _ _ (Ne.symm (a.argFresh harg)), hu]
        cases n with
        | zero => trivial
        | succ n =>
          let rest := if g.act = .store then [] else
            [address g g.ptr', readAt g.loaded g.ptr', compareVals g.result g.arg g.loaded]
          have hvb : v.frame.body = writeAt g.arg g.ptr :: rest := by simp [v, set, Shape.rest, hk, rest]
          rw [Clif.runLoop_succ, store_step ha hvb (Clif.Regs.set_same ..) hv]
          have hvm : v.mem = s.mem := rfl
          rw [hvm]
          cases hst : s.mem.store notrapFlags A 16 x with
          | stuck msg => trivial
          | trap c => exact False.elim (Clif.Mem.store_notrap rfl _ _ _ c hst)
          | ok m' =>
            let w := advance v rest m'
            change SourceEffect _ A s.mem x (Clif.runLoop env p n w)
            cases n with
            | zero => trivial
            | succ n =>
              first
              | have k : g.act = .store := hk
                have hbt : w.frame.body = [] := by simp [w, rest, advance, k]
                have ht : w.frame.term = .ret [] := by simpa [w, v, advance, set, Shape.returns, g, k] using hterm
                have hty : Clif.AbiParam.tys w.frame.func.sig.returns = [] := by
                  simp [w, v, advance, set, hrty, k, Action.retType, Clif.AbiParam.tys]
                rw [Clif.runLoop_succ, ret_step (s := w) (vals := []) hbt ht he.callers rfl hty.symm]
                simp only [SourceEffect, k]
                exact ⟨m', hst, trivial, _, rfl⟩
              | have k : g.act = .verify := hk
                have fr := a.compareFresh k
                have hbt : w.frame.body = address g g.ptr' :: [readAt g.loaded g.ptr', compareVals g.result g.arg g.loaded] := by
                  simp [w, advance, rest, k]
                have he' := address_step (env := env) (p := p) hbt hLookup (hslot b hLookup)
                rw [Clif.runLoop_succ, he']
                let w' := set w [readAt g.loaded g.ptr', compareVals g.result g.arg g.loaded] g.ptr' (pval A)
                change SourceEffect _ _ _ _ (Clif.runLoop env p n w')
                cases n with
                | zero => trivial
                | succ n =>
                  rw [Clif.runLoop_succ, load_step (s := w') ha rfl (Clif.Regs.set_same ..)]
                  have me : w'.mem = m' := rfl
                  rw [me, reload_pair hst]
                  let w'' := set w' [compareVals g.result g.arg g.loaded] g.loaded ⟨.i128, x⟩
                  change SourceEffect _ _ _ _ (Clif.runLoop env p n w'')
                  cases n with
                  | zero => trivial
                  | succ n =>
                    have hreg : w''.frame.regs g.arg = some ⟨.i128, x⟩ := by
                      change ((v.frame.regs.set g.ptr' (pval A)).set g.loaded ⟨.i128, x⟩) g.arg = _
                      rw [Clif.Regs.set_other _ _ (Ne.symm fr.2), Clif.Regs.set_other _ _ (Ne.symm fr.1)]
                      exact hv
                    rw [Clif.runLoop_succ, cmp_step (s := w'') rfl hreg (Clif.Regs.set_same ..)]
                    let last := set w'' [] g.result ⟨.i8, 1⟩
                    change SourceEffect _ _ _ _ (Clif.runLoop env p n last)
                    cases n with
                    | zero => trivial
                    | succ n =>
                      have ht : last.frame.term = .ret [g.result] := by
                        simpa [last, w'', w', w, v, advance, set, Shape.returns, g, k] using hterm
                      have ht' : Clif.AbiParam.tys last.frame.func.sig.returns = [.i8] := by
                        simp [last, w'', w', w, v, advance, set, hrty, k, Action.retType, Clif.AbiParam.tys]
                      rw [Clif.runLoop_succ, ret_single (s := last) rfl ht he.callers (Clif.Regs.set_same ..) ht']
                      simp only [SourceEffect, k]
                      exact ⟨m', hst, trivial, _, rfl⟩

end E2E.I128Stack
