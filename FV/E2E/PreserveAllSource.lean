import FV.Clif.Run

namespace E2E.PreserveAll

/-- Ordinary register arguments, no return values, and an explicit PreserveAll convention. -/
def calleeSig (arity : Nat) : Clif.Signature :=
  { params := List.replicate arity { ty := .i64 }, callConv := some .preserveAll }

private def callStmt (ptr : Clif.ValueId) (sig arity : Nat) : Clif.Stmt :=
  { inst := .callIndirect sig ptr (List.replicate arity ptr) }

private inductive Script (f : Clif.Function) (ptr : Clif.ValueId) :
    List Nat → List Clif.Stmt → Type where
  | nil : Script f ptr [] []
  | cons {sig arity calls body} (lookup : f.sigDecls.lookup sig = some (calleeSig arity))
      (arityBound : arity ≤ 8) (tail : Script f ptr calls body) :
      Script f ptr (arity :: calls) (callStmt ptr sig arity :: body)

private def recognize (f : Clif.Function) (ptr : Clif.ValueId) :
    (body : List Clif.Stmt) → Option (Σ calls : List Nat, Script f ptr calls body)
  | [] => some ⟨[], .nil⟩
  | ⟨[], .callIndirect sig callee args⟩ :: rest => do
    let arity := args.length
    if h : callee = ptr ∧ args = List.replicate arity ptr ∧ arity ≤ 8 ∧
        f.sigDecls.lookup sig = some (calleeSig arity) then
      let ⟨calls, tail⟩ ← recognize f ptr rest
      have hs : (⟨[], .callIndirect sig callee args⟩ : Clif.Stmt) = callStmt ptr sig arity := by
        rw [h.1, h.2.1]
        rfl
      return ⟨arity :: calls, by rw [hs]; exact .cons h.2.2.2 h.2.2.1 tail⟩
    else none
  | _ => none

structure Source (f : Clif.Function) where
  calls : List Nat
  block : Clif.Block
  ptr : Clif.ValueId
  blocks : f.blocks = [block]
  slots : f.slots = []
  sigArgs : f.sig.params = [{ ty := .i64 }]
  sigRet : f.sig.returns = []
  callConv : f.sig.callConv = none ∨ f.sig.callConv = some .systemV ∨ f.sig.callConv = some .fast
  params : block.params = [(ptr, .i64)]
  term : block.term = .ret []
  script : Script f ptr calls block.body

/-- Check the original CLIF, keeping the arity of each ordinary indirect call in order. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [block] := f.blocks | none
  let [(ptr, .i64)] := block.params | none
  let ⟨calls, script⟩ ← recognize f ptr block.body
  if h : f.blocks = [block] ∧ f.slots = [] ∧ f.sig.params = [{ ty := .i64 }] ∧
      f.sig.returns = [] ∧
      (f.sig.callConv = none ∨ f.sig.callConv = some .systemV ∨ f.sig.callConv = some .fast) ∧
      block.params = [(ptr, .i64)] ∧ block.term = .ret [] then
    let ⟨hb, hs, ha, hr, hc, hp, ht⟩ := h
    some ⟨calls, block, ptr, hb, hs, ha, hr, hc, hp, ht, script⟩
  else none

/-- Program functions take precedence over the ordinary external-call semantics. -/
def ExternalAt (p : Clif.Program) (addr : BitVec 64) (mem : Clif.Mem) : Prop :=
  p.funcs.find? (fun f => (mem.symbols f.name) == some addr.toNat) = none

/-- The actual external-call result at each arity, threading consecutive source memories in
program order. Routing is checked again at each call, since external code can change memory. -/
inductive CallTrace (env : Clif.Env) (p : Clif.Program) (addr : BitVec 64) :
    List Nat → Clif.Mem → Clif.Mem → Prop where
  | nil (mem : Clif.Mem) : CallTrace env p addr [] mem mem
  | cons {arity calls before after final} (external : ExternalAt p addr before)
      (call : Clif.callExternAt env p before (calleeSig arity) addr.toNat
        (List.replicate arity ⟨.i64, addr⟩) = .ok ([], after))
      (tail : CallTrace env p addr calls after final) :
      CallTrace env p addr (arity :: calls) before final

private def state (f : Clif.Function) (ptr : Clif.ValueId) (addr : BitVec 64)
    (body : List Clif.Stmt) (mem : Clif.Mem) : Clif.State :=
  ⟨⟨f, Clif.Regs.empty.set ptr ⟨.i64, addr⟩, [], body, .ret []⟩, [], mem⟩

private theorem getMany_pointer (fr : Clif.Frame) (ptr : Clif.ValueId) (addr : BitVec 64)
    (h : fr.regs ptr = some ⟨.i64, addr⟩) (n : Nat) :
    fr.getMany (List.replicate n ptr) = .ok (List.replicate n ⟨.i64, addr⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Clif.Frame.getMany, Clif.Frame.get, h, ih]

private theorem step_call {env p f ptr} {addr : BitVec Clif.Ty.i64.width} {body mem sig arity}
    (lookup : f.sigDecls.lookup sig = some (calleeSig arity)) (ext : ExternalAt p addr mem) :
    Clif.step env p (state f ptr addr (callStmt ptr sig arity :: body) mem) =
      Clif.StepResult.ofRes (Clif.callExternAt env p mem (calleeSig arity) (@BitVec.toNat 64 addr)
        (List.replicate arity ⟨.i64, addr⟩)) fun (vals, after) =>
          Clif.continueWith (state f ptr addr (callStmt ptr sig arity :: body) mem) body [] vals after := by
  let s := state f ptr addr (callStmt ptr sig arity :: body) mem
  have hget := getMany_pointer s.frame ptr addr (Clif.Regs.set_same ..) arity
  have hptr : s.frame.get ptr = .ok ⟨.i64, addr⟩ := by
    simp [s, state, Clif.Frame.get]
  change Clif.step env p s = _
  rw [show Clif.step env p s = Clif.stepCallIndirect env p s body [] sig ptr
    (List.replicate arity ptr) from rfl]
  have hlookup : s.frame.func.sigDecls.lookup sig = some (calleeSig arity) := lookup
  have hext : p.funcs.find? (fun f => (s.mem.symbols f.name) == some addr.toNat) = none := ext
  simp [Clif.stepCallIndirect, hlookup, hptr, hget, Clif.Val.as?, bind, Clif.Res.bind,
    Clif.Res.ofOption]
  rw [hext]
  rfl

private theorem step_ret {env p f ptr addr mem} (ret : f.sig.returns = []) :
    Clif.step env p (state f ptr addr [] mem) = .done [] mem.leave := by
  have hfree : mem.free [] = mem := by cases mem; simp [Clif.Mem.free]
  simp [Clif.step, state, Clif.stepTerm, Clif.Frame.getMany, Clif.returnValues, Clif.checkTys,
    Clif.AbiParam.tys, ret, hfree]

private theorem Source.init {f : Clif.Function} (s : Source f) {p : Clif.Program}
    (hf : p.func? f.name = some f) (addr : BitVec 64) (mem : Clif.Mem) :
    Clif.initState p f.name [⟨.i64, addr⟩] mem =
      .ok (state f s.ptr addr s.block.body (Clif.enterSlots f mem).2) := by
  have hs : (Clif.enterSlots f mem).1 = [] := by
    unfold Clif.enterSlots
    split
    · simp [s.slots, Clif.bumpSlots]
    · split <;> simp [s.slots, Clif.bumpSlots, Clif.placeSlots]
  cases h : Clif.enterSlots f mem with
  | mk slots m =>
    simp only [h] at hs
    simp [Clif.initState, hf, Clif.enterFunc, Clif.Function.entry?, s.blocks, s.params, s.sigArgs,
      Clif.checkTys, Clif.AbiParam.tys, state, h, hs, s.term]

private theorem Script.run {f ptr calls body} (script : Script f ptr calls body)
    {env p addr before final} (ret : f.sig.returns = [])
    (trace : CallTrace env p addr calls before final) {fuel : Nat} (enough : calls.length < fuel) :
    Clif.runLoop env p fuel (state f ptr addr body before) = .returned [] final.leave := by
  induction script generalizing before final fuel with
  | nil =>
    cases trace
    cases fuel with
    | zero => simp at enough
    | succ fuel => rw [Clif.runLoop_succ, step_ret ret]
  | cons lookup _ tail ih =>
    cases trace with
    | cons ext call trace =>
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
        rw [Clif.runLoop_succ, step_call lookup ext, call]
        exact ih trace (by simp at enough; omega)

/-- The recognized source returns void and leaves the last memory observed by the external
calls. Entry and return still use CLIF's ordinary slot-placement bookkeeping. -/
theorem Source.run {f : Clif.Function} (s : Source f) {env p addr mem final}
    (hf : p.func? f.name = some f)
    (trace : CallTrace env p addr s.calls (Clif.enterSlots f mem).2 final) :
    Clif.runWith env p f.name [⟨.i64, addr⟩] mem (s.calls.length + 1) =
      .returned [] final.leave := by
  unfold Clif.runWith
  rw [s.init hf]
  exact s.script.run s.sigRet trace (Nat.lt_succ_self _)

private theorem Script.trace_of_run {f ptr calls body} (script : Script f ptr calls body)
    {env p addr before post vals fuel} (ret : f.sig.returns = [])
    (external : ExternalAt p addr before)
    (stable : ∀ {arity m m'}, ExternalAt p addr m →
      Clif.callExternAt env p m (calleeSig arity) addr.toNat
        (List.replicate arity ⟨.i64, addr⟩) = .ok ([], m') → ExternalAt p addr m')
    (run : Clif.runLoop env p fuel (state f ptr addr body before) = .returned vals post) :
    ∃ final, CallTrace env p addr calls before final ∧ vals = [] ∧ post = final.leave := by
  induction script generalizing before fuel with
  | nil =>
    cases fuel with
    | zero => simp at run
    | succ fuel =>
      rw [Clif.runLoop_succ, step_ret ret] at run
      cases run
      exact ⟨before, .nil before, rfl, rfl⟩
  | @cons sig arity calls body lookup _ tail ih =>
    cases fuel with
    | zero => simp at run
    | succ fuel =>
      rw [Clif.runLoop_succ, step_call lookup external] at run
      cases h : Clif.callExternAt env p before (calleeSig arity) addr.toNat
          (List.replicate arity ⟨.i64, addr⟩) with
      | trap c => simp [h] at run
      | stuck msg => simp [h] at run
      | ok out =>
        obtain ⟨results, after⟩ := out
        cases results with
        | cons result results => simp [h, Clif.continueWith, Clif.Regs.setMany] at run
        | nil =>
          have hr : Clif.runLoop env p fuel (state f ptr addr body after) = .returned vals post := by
            simpa only [h, Clif.StepResult.ofRes_ok, Clif.continueWith, Clif.Regs.setMany_nil, state] using run
          obtain ⟨final, trace, hv, hm⟩ := ih (stable external h) hr
          exact ⟨final, .cons external h trace, hv, hm⟩

/-- A successful ordinary run yields the same ordered trace, provided an external target
stays external after returning. In particular, fixed symbol maps satisfy that premise. -/
theorem Source.trace_of_run {f : Clif.Function} (s : Source f) {env p addr mem post vals fuel}
    (hf : p.func? f.name = some f)
    (external : ExternalAt p addr (Clif.enterSlots f mem).2)
    (stable : ∀ {arity m m'}, ExternalAt p addr m →
      Clif.callExternAt env p m (calleeSig arity) addr.toNat
        (List.replicate arity ⟨.i64, addr⟩) = .ok ([], m') → ExternalAt p addr m')
    (run : Clif.runWith env p f.name [⟨.i64, addr⟩] mem fuel = .returned vals post) :
    ∃ final, CallTrace env p addr s.calls (Clif.enterSlots f mem).2 final ∧
      vals = [] ∧ post = final.leave := by
  unfold Clif.runWith at run
  rw [s.init hf] at run
  exact s.script.trace_of_run s.sigRet external stable run

/-- The ordinary-call premise is realizable for every checked script, including scripts with
different arities: a single ordinary external can return no values and leave memory unchanged. -/
theorem Source.exists_run {f : Clif.Function} (s : Source f) :
    ∃ (env : Clif.Env) (p : Clif.Program) (addr : BitVec 64) (mem : Clif.Mem),
      p.func? f.name = some f ∧
      CallTrace env p addr s.calls (Clif.enterSlots f mem).2 mem ∧
      Clif.runWith env p f.name [⟨.i64, addr⟩] mem (s.calls.length + 1) = .returned [] mem := by
  let p : Clif.Program := { funcs := [f] }
  let symbol := if f.name = "external" then "callee" else "external"
  have hsymbol : symbol ≠ f.name := by
    by_cases h : f.name = "external"
    · simp [symbol, h]
    · simpa [symbol, h] using Ne.symm h
  let addr : BitVec 64 := 1
  let mem : Clif.Mem := { symbols := fun n => if n = f.name then none else some addr.toNat }
  let env : Clif.Env := { names := [symbol], extern := fun _ => some fun _ m => .returned [] m }
  have hf : p.func? f.name = some f := by simp [Clif.Program.func?, p]
  have ext : ExternalAt p addr mem := by simp [ExternalAt, p, mem]
  have trace (calls : List Nat) : CallTrace env p addr calls mem mem := by
    induction calls with
    | nil => exact .nil mem
    | cons n calls ih =>
      apply CallTrace.cons ext _ ih
      simp [Clif.callExternAt, env, mem, hsymbol, Clif.checkTys, calleeSig,
        Clif.AbiParam.tys, List.map_replicate]
  have entryMem : (Clif.enterSlots f mem).2 = mem := by
    simp [Clif.enterSlots, Clif.bumpSlots, mem, s.slots]
  have runTrace : CallTrace env p addr s.calls (Clif.enterSlots f mem).2 mem := by
    rw [entryMem]
    exact trace s.calls
  exact ⟨env, p, addr, mem, hf, runTrace, s.run hf runTrace⟩

end E2E.PreserveAll
