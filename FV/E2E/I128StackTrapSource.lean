import FV.E2E.I128StackSource
import FV.E2E.I128AmodesSource

namespace E2E.I128StackTrap
open Backend Backend.Proof I128Stack
set_option autoImplicit false

abbrev Id := Clif.ValueId
abbrev flags := I128Amodes.flags

structure Shape where
  slot : Clif.SlotId
  arg : Id
  ptr : Id
  loaded : Id
  result : Id
  offset : Nat

def Shape.addr (g : Shape) : Clif.Stmt := ⟨[g.ptr], .stackAddr .i64 g.slot 0⟩
def Shape.store (g : Shape) : Clif.Stmt := ⟨[], .store .store .i128 flags g.arg g.ptr g.offset⟩
def Shape.load (g : Shape) : Clif.Stmt := ⟨[g.loaded], .load .load .i128 flags g.ptr g.offset⟩
def Shape.compare (g : Shape) : Clif.Stmt := ⟨[g.result], .icmp .eq .i128 g.arg g.loaded⟩
def Shape.code (g : Shape) : List Clif.Stmt := [g.addr, g.store, g.load, g.compare]

structure Source (f : Clif.Function) where
  shape : Shape
  block : Clif.Block
  entry : f.blocks = [block]
  params : block.params = [(shape.arg,.i128)]
  body : block.body = shape.code
  term : block.term = .ret [shape.result]
  sigArgs : f.sig.params = [{ty := .i128}]
  sigRet : f.sig.returns = [{ty := .i8}]
  addrFresh : shape.ptr ≠ shape.arg
  loadFresh : shape.loaded ≠ shape.arg
  decl : Clif.StackSlot
  slots : f.slots = [(shape.slot, decl)]
  slotFits : shape.offset + 16 ≤ decl.size
  slotOff : Nat
  slotLayout : (Backend.slotLayout f.slots).1.lookup shape.slot = some slotOff

def Source.offset {f : Clif.Function} (a : Source f) : Nat := a.slotOff + a.shape.offset

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [⟨[ptr], .stackAddr .i64 slot 0⟩, ⟨[], .store .store .i128 _ arg _ off⟩, ⟨[loaded], .load ..⟩,
    ⟨[result], .icmp ..⟩] := b.body | none
  let g : Shape := ⟨slot,arg,ptr,loaded,result,off.toNat⟩
  let [(_, decl)] := f.slots | none
  match ho : (Backend.slotLayout f.slots).1.lookup g.slot with
  | none => none
  | some n =>
    if h : f.blocks = [b] ∧ b.params = [(g.arg,.i128)] ∧ b.body = g.code ∧ b.term = .ret [g.result] ∧
        f.sig.params = [{ty := .i128}] ∧ f.sig.returns = [{ty := .i8}] ∧ g.ptr ≠ g.arg ∧ g.loaded ≠ g.arg ∧
        f.slots = [(g.slot, decl)] ∧ g.offset + 16 ≤ decl.size then
      let ⟨hb,hp,hc,ht,ha,hr,hn,hn',hd,hfit⟩ := h
      some ⟨g,b,hb,hp,hc,ht,ha,hr,hn,hn',decl,hd,hfit,n,ho⟩
    else none

theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok ([[(.reg (.x 0),8),(.reg (.x 1),8)]],0) ∧
      Stock.retLocs128 f.sig = .ok [[.x 0]] := by
  constructor
  · unfold Stock.sigArgLocs128
    rw [a.sigArgs]; rfl
  · unfold Stock.retLocs128 sigRets
    rw [a.sigArgs,a.sigRet]; rfl

private def set (s : Clif.State) (tail : List Clif.Stmt) (d : Id) (v : Clif.Val) : Clif.State :=
  {s with frame := {s.frame with regs := s.frame.regs.set d v, body := tail}}
private def advance (s : Clif.State) (tail : List Clif.Stmt) (m : Clif.Mem) : Clif.State :=
  {s with frame := {s.frame with body := tail}, mem := m}
private def ptr (b : Nat) : Clif.Val := Clif.Val.ofInt .i64 b

private theorem eff {b d : Nat} (h : b + d < 2^64) : Clif.effAddr (ptr b) d = b + d := by
  have hb : b < 2^64 := by omega
  have hb' : (ptr b).toNat = b := by
    simp [ptr, Clif.Val.ofInt, Clif.Val.toNat, Clif.Ty.width, BitVec.ofInt_natCast, Nat.mod_eq_of_lt hb]
  unfold Clif.effAddr
  rw [hb', ← Int.natCast_add, Int.emod_eq_of_lt (by omega) (by exact_mod_cast h), Int.toNat_natCast]

private theorem storeStep {env : Clif.Env} {p : Clif.Program} {s : Clif.State} {g : Shape} {tail : List Clif.Stmt}
    {b : Nat} {x : BitVec 128} (bound : b + g.offset < 2^64) (body : s.frame.body = g.store :: tail)
    (hp : s.frame.regs g.ptr = some (ptr b)) (hx : s.frame.regs g.arg = some ⟨.i128,x⟩) :
    Clif.step env p s = Clif.StepResult.ofRes (s.mem.store flags (b+g.offset) 16 x) (fun m => .next (advance s tail m)) := by
  simp [Clif.step, body, Shape.store, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, Clif.Val.as?, hp, hx,
    Clif.Res.ofOption, bind, Clif.Res.bind, Clif.Res.check, Clif.StoreOp.size, Clif.Ty.bytes, Clif.Ty.width, eff bound]
  cases s.mem.store flags (b+g.offset) 16 x <;> simp [Clif.continueWith, Clif.Regs.setMany, advance]

private theorem loadStep {env : Clif.Env} {p : Clif.Program} {s : Clif.State} {g : Shape} {tail : List Clif.Stmt}
    {b : Nat} (bound : b + g.offset < 2^64) (body : s.frame.body = g.load :: tail)
    (hp : s.frame.regs g.ptr = some (ptr b)) :
    Clif.step env p s = Clif.StepResult.ofRes (s.mem.load flags (b+g.offset) 16 128)
      (fun x => .next (set s tail g.loaded ⟨.i128,x⟩)) := by
  simp [Clif.step, body, Shape.load, Clif.evalInst, Clif.Frame.get, hp, Clif.Res.ofOption, bind, Clif.Res.bind,
    Clif.Res.check, Clif.LoadOp.size, Clif.LoadOp.signed, Clif.Ty.bytes, Clif.Ty.width, eff bound]
  cases s.mem.load flags (b+g.offset) 16 128 <;> simp [Clif.continueWith, Clif.Regs.setMany, set]

private theorem reload {m m' : Clif.Mem} {A : Nat} {x : BitVec 128}
    (hs : m.store flags A 16 x = .ok m') : m'.load flags A 16 128 = .ok x := by
  unfold Clif.Mem.store at hs
  obtain ⟨_, hv, hs⟩ := res_bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := res_bind_eq_ok hs
  have h := checkAccess_ok hv
  change Clif.Res.ok (m.writeBits false A 16 x) = .ok m' at hs
  cases hs
  have hr : (m.writeBits false A 16 x).readBits false A 16 128 = some x := by
    simpa only [Nat.reduceMul, BitVec.setWidth_eq] using Clif.Mem.readBits_writeBits m false A 16 x
  simp [Clif.Mem.load, Clif.Mem.checkAccess, Clif.Mem.writeBits_valid, I128Amodes.flags, hr, h,
    bind, Clif.Res.bind, Clif.Res.ofOption]

private theorem Source.slot_exists {f : Clif.Function} (a : Source f) {s : Clif.State}
    (ids : s.frame.slots.map (·.1) = f.slots.map (·.1)) :
    ∃ b, s.frame.slots.lookup a.shape.slot = some b := by
  rw [a.slots] at ids
  cases he : s.frame.slots with
  | nil => simp [he] at ids
  | cons kv rest =>
    have hkey : kv.1 = a.shape.slot := by
      rw [he] at ids
      exact (List.cons.inj ids).1
    cases kv with
    | mk k b =>
      change k = a.shape.slot at hkey
      exact ⟨b, by simp [hkey]⟩

/-- Valid, writable stack memory executes the original store, reload, and equality test. -/
theorem Source.run {f : Clif.Function} (a : Source f) {env : Clif.Env} {p : Clif.Program}
    {s : Clif.State} {A : Nat} {x : BitVec 128} (he : ClifEntry f [⟨.i128,x⟩] s)
    (place : ∀ b, s.frame.slots.lookup a.shape.slot = some b → b + a.shape.offset = A)
    (fit : A < 2^64) (valid : s.mem.valid A 16 = true) (writable : s.mem.readonlyAt A 16 = false)
    (fuel : Nat) :
    ∃ m', s.mem.store flags A 16 x = .ok m' ∧
      Clif.runLoop env p (fuel + 5) s = .returned [⟨.i8,1⟩] ((m'.free (s.frame.slots.map (·.2))).leave) := by
  let g := a.shape
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := he.entry
  have hb' : b = a.block := by simpa [Clif.Function.entry?,a.entry] using hb.symm
  subst b
  rw [a.body] at hbody
  rw [a.params] at hregs
  have harg : s.frame.regs g.arg = some ⟨.i128,x⟩ := by
    rw [← Option.some.inj hregs]; exact Clif.Regs.set_same ..
  obtain ⟨b, hl⟩ := a.slot_exists he.slotIds
  let v := set s [g.store,g.load,g.compare] g.ptr (ptr b)
  have step : Clif.step env p s = .next v := by
    simp [Clif.step, hbody, Shape.code, Shape.addr, Clif.evalInst, hl, g, ptr, Clif.Res.ofOption,
      bind, Clif.Res.bind, Clif.continueWith, Clif.Regs.setMany, set, v]
  have addr : b + g.offset = A := place b hl
  have bounded : b + g.offset < 2^64 := addr ▸ fit
  have arg : v.frame.regs g.arg = some ⟨.i128,x⟩ :=
    (Clif.Regs.set_other _ _ (Ne.symm a.addrFresh)).trans harg
  let m := s.mem.writeBits false A 16 x
  have hs : s.mem.store flags A 16 x = .ok m := by
    simp [Clif.Mem.store, Clif.Mem.checkAccess, Clif.Res.check, valid, writable, m, I128Amodes.flags,
      bind, Clif.Res.bind, pure]
  refine ⟨m, hs, ?_⟩
  rw [Clif.runLoop_succ, step]
  change Clif.runLoop env p (fuel + 4) v = _
  rw [Clif.runLoop_succ, storeStep (g := g) bounded rfl (Clif.Regs.set_same ..) arg, addr,
    show v.mem = s.mem from rfl, hs]
  let w := advance v [g.load,g.compare] m
  change Clif.runLoop env p (fuel + 3) w = _
  rw [Clif.runLoop_succ, loadStep (g := g) bounded rfl (Clif.Regs.set_same ..), addr,
    show w.mem = m from rfl, reload hs]
  let z := set w [g.compare] g.loaded ⟨.i128,x⟩
  let last := set z [] g.result ⟨.i8,1⟩
  change Clif.runLoop env p (fuel + 2) z = _
  have ax : z.frame.regs g.arg = some ⟨.i128,x⟩ :=
    (Clif.Regs.set_other _ _ (Ne.symm a.loadFresh)).trans arg
  have lx : z.frame.regs g.loaded = some ⟨.i128,x⟩ := Clif.Regs.set_same ..
  have cmp : Clif.step env p z = .next last := by
    simp [Clif.step, show z.frame.body = [g.compare] from rfl, Shape.compare, Clif.evalInst, Clif.Frame.getAs,
      Clif.Val.as?, Clif.Frame.get, ax, lx, Clif.Res.ofOption, bind, Clif.Res.bind, Clif.Sem.icmp,
      Clif.Sem.bool8, Clif.Sem.intcc, Clif.continueWith, Clif.Regs.setMany, last, set]
    have eq : (if x = x then 1#8 else 0#8) = 1#8 := ite_eq_left rfl
    exact congrArg (fun v : BitVec 8 => z.frame.regs.set g.result ⟨.i8,v⟩) eq
  have ht : last.frame.term = .ret [g.result] := hterm.trans a.term
  have hr : Clif.AbiParam.tys last.frame.func.sig.returns = [.i8] := by
    change Clif.AbiParam.tys s.frame.func.sig.returns = _
    rw [he.func,a.sigRet]; rfl
  have hx : last.frame.regs g.result = some ⟨.i8,1⟩ := Clif.Regs.set_same ..
  have ret : Clif.step env p last = .done [⟨.i8,1⟩] ((m.free (s.frame.slots.map (·.2))).leave) := by
    simp [Clif.step, show last.frame.body = [] from rfl, Clif.stepTerm, ht, Clif.returnValues,
      Clif.Frame.getMany, Clif.Frame.get, Clif.Res.ofOption, hx, bind, Clif.Res.bind, Clif.checkTys, hr,
      Clif.Res.check, show last.callers = [] from he.callers, show last.mem = m from rfl,
      show last.frame.slots = s.frame.slots from rfl]
  rw [Clif.runLoop_succ, cmp]
  change Clif.runLoop env p (fuel + 1) last = _
  rw [Clif.runLoop_succ, ret]

end E2E.I128StackTrap
