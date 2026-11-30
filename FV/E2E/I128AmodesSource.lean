import FV.E2E.I128AmodesAddress
import FV.Backend.Lowering.StockI128
import FV.Backend.Proof.IselMemSem

namespace E2E.I128Amodes

open Backend Backend.Proof

abbrev Id := Clif.ValueId

inductive Setup where
  | base (arg : Id)
  | add (arg lit ptr : Id) (k : BitVec 64)
  | sext (arg ptr : Id)
  | indexed (base index ext sum lit ptr : Id) (k : BitVec 64)

def Setup.addr : Setup → Addr
  | .base _ => ⟨.base, 0⟩
  | .add _ _ _ k => ⟨.base, k⟩
  | .sext .. => ⟨.index, 0⟩
  | .indexed _ _ _ _ _ _ k => ⟨.sum, k⟩

def Setup.ptr : Setup → Id
  | .base a => a
  | .add _ _ d _ | .sext _ d | .indexed _ _ _ _ _ d _ => d

def Setup.params : Setup → List (Id × Clif.Ty)
  | .base x | .add x _ _ _ => [(x, .i64)]
  | .sext x _ => [(x, .i32)]
  | .indexed x y .. => [(x, .i64), (y, .i32)]

def Setup.fresh : Setup → Prop
  | .base _ | .sext .. => True
  | .add x k .. => x ≠ k
  | .indexed x y e a k .. => x ≠ y ∧ x ≠ e ∧ a ≠ k

instance (q : Setup) : Decidable q.fresh := by cases q <;> unfold Setup.fresh <;> infer_instance

private def icon (d : Id) (x : BitVec 64) : Clif.Stmt := ⟨[d], .iconst .i64 x⟩
private def addStmt (d x y : Id) : Clif.Stmt := ⟨[d], .binary .iadd .i64 x y⟩
private def sx (d x : Id) : Clif.Stmt := ⟨[d], .extend .sextend .i64 x⟩

def Setup.code : Setup → List Clif.Stmt
  | .base _ => []
  | .add x l d k => [icon l k, addStmt d x l]
  | .sext x d => [sx d x]
  | .indexed x y e a l d k => [sx e y, addStmt a x e, icon l k, addStmt d a l]

def flags : Clif.MemFlags := { trapCode := some .heapOob }

private def access (ptr result : Id) (off : Int) : List Clif.Stmt :=
  [⟨[result], .load .load .i128 flags ptr off⟩, ⟨[], .store .store .i128 flags result ptr off⟩]

private def recognize (ptr : Id) : List Clif.Stmt → Option Setup
  | [] => some (.base ptr)
  | [⟨[_], .extend .sextend .i64 x⟩] => some (.sext x ptr)
  | [⟨[l], .iconst .i64 k⟩, ⟨[_], .binary .iadd .i64 x _⟩] => some (.add x l ptr k)
  | [⟨[e], .extend .sextend .i64 y⟩, ⟨[a], .binary .iadd .i64 x _⟩,
    ⟨[l], .iconst .i64 k⟩, ⟨[_], .binary .iadd .i64 _ _⟩] => some (.indexed x y e a l ptr k)
  | _ => none

structure Source (f : Clif.Function) where
  block : Clif.Block
  setup : Setup
  result : Id
  off : Int
  entry : f.blocks = [block]
  slots : f.slots = []
  sigArgs : f.sig.params = setup.addr.profile.types.map (fun ty => { ty })
  sigRet : f.sig.returns = [{ ty := .i128 }]
  params : block.params = setup.params
  body : block.body = setup.code ++ access setup.ptr result off
  term : block.term = .ret [result]
  distinct : result ≠ setup.ptr
  fresh : setup.fresh

def Source.addr {f : Clif.Function} (q : Source f) : Addr := q.setup.addr.disp (BitVec.ofInt 64 q.off)

/-- Read the original CLIF and require one load, its value as the store operand, and
that same value as the return, using one effective address in both memory operations. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let _ :: ⟨[result], .load .load .i128 _ ptr off⟩ :: pre := b.body.reverse | none
  let q ← recognize ptr pre.reverse
  if h : f.blocks = [b] ∧ f.slots = [] ∧ f.sig.params = q.addr.profile.types.map (fun ty => { ty }) ∧
      f.sig.returns = [{ ty := .i128 }] ∧ b.params = q.params ∧ b.body = q.code ++ access q.ptr result off ∧
      b.term = .ret [result] ∧ result ≠ q.ptr ∧ q.fresh then
    let ⟨hb, hs, ha, hr, hp, hd, ht, hne, hf⟩ := h
    some ⟨b, q, result, off, hb, hs, ha, hr, hp, hd, ht, hne, hf⟩
  else none

theorem Source.abi {f : Clif.Function} (a : Source f) :
    Stock.sigArgLocs128 f.sig = .ok (a.addr.profile.locs, 0) ∧ Stock.retLocs128 f.sig = .ok [[.x 0, .x 1]] := by
  unfold Source.addr Stock.sigArgLocs128 Stock.retLocs128 sigRets sigParamBytes sigArgLocs Backend.sigArgs
  rw [a.sigArgs, a.sigRet]
  cases a.setup <;> constructor <;> first | rfl | cbv

private def write (cs : Clif.State) (tail : List Clif.Stmt) (r : Id) (v : Clif.Val) : Clif.State :=
  { cs with frame := { cs.frame with regs := cs.frame.regs.set r v, body := tail } }

private theorem step_icon {env p cs d x tail} (h : cs.frame.body = icon d x :: tail) :
    Clif.step env p cs = .next (write cs tail d ⟨.i64, x⟩) := by
  simp [Clif.step, h, icon, Clif.evalInst, pure, Clif.continueWith, write]

private theorem step_add {env p cs d x y tail} {a b : BitVec 64}
    (h : cs.frame.body = addStmt d x y :: tail)
    (ha : cs.frame.regs x = some ⟨.i64, a⟩) (hb : cs.frame.regs y = some ⟨.i64, b⟩) :
    Clif.step env p cs = .next (write cs tail d ⟨.i64, a + b⟩) := by
  simp [Clif.step, h, addStmt, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, ha, hb,
    Clif.Res.ofOption, Clif.Val.as?, Clif.BinaryOp.isShift, Clif.Sem.binary, Clif.Sem.iadd,
    Clif.continueWith, write, bind, Clif.Res.bind, pure] <;> rfl

private theorem step_sx {env p cs d x tail} {a : BitVec 32}
    (h : cs.frame.body = sx d x :: tail) (ha : cs.frame.regs x = some ⟨.i32, a⟩) :
    Clif.step env p cs = .next (write cs tail d ⟨.i64, a.signExtend 64⟩) := by
  simp [Clif.step, h, sx, Clif.evalInst, Clif.Frame.get, ha, Clif.Res.ofOption, Clif.Res.check,
    Clif.Ty.width, Clif.Sem.sextend, Clif.continueWith, write, bind, Clif.Res.bind, pure] <;> rfl

private theorem take_step {env p cs next fuel} (h : Clif.step env p cs = .next next) :
    Clif.runLoop env p (fuel + 1) cs = Clif.runLoop env p fuel next := by rw [Clif.runLoop_succ, h]

private theorem Setup.run {q : Setup} {env : Clif.Env} {p : Clif.Program} {cs : Clif.State}
    {s : Arm.ArmState} {tail : List Clif.Stmt} (hf : q.fresh)
    (hb : cs.frame.body = q.code ++ tail)
    (seed : Clif.Regs.empty.setMany (q.params.map (·.1)) (q.addr.profile.args s) = some cs.frame.regs)
    (fuel : Nat) :
    ∃ u, Clif.runLoop env p (fuel + q.code.length) cs = Clif.runLoop env p fuel u ∧
      u.frame.body = tail ∧ u.frame.regs q.ptr = some ⟨.i64, q.addr.eval s⟩ ∧
      u.frame.term = cs.frame.term ∧ u.frame.func = cs.frame.func ∧ u.frame.slots = cs.frame.slots ∧
      u.callers = cs.callers ∧ u.mem = cs.mem := by
  cases q with
  | base x =>
    have h := Option.some.inj seed
    exact ⟨cs, rfl, hb, by rw [← h]; simp [Setup.ptr, Setup.addr, Addr.eval, Profile.baseAddr], rfl, rfl, rfl, rfl, rfl⟩
  | add x l d k =>
    have h := Option.some.inj seed
    let a := write cs (addStmt d x l :: tail) l ⟨.i64, k⟩
    let b := write a tail d ⟨.i64, xreg 0 s + k⟩
    have hx : a.frame.regs x = some ⟨.i64, xreg 0 s⟩ := by
      change (cs.frame.regs.set l ⟨.i64, k⟩) x = _
      rw [Clif.Regs.set_other _ _ hf, ← h]
      simp
    have hs : Clif.runLoop env p (fuel + 2) cs = Clif.runLoop env p fuel b := by
      rw [show fuel + 2 = fuel + 1 + 1 by omega, take_step (next := a) (step_icon hb),
        take_step (next := b) (step_add rfl hx (Clif.Regs.set_same ..))]
    exact ⟨b, hs, rfl, Clif.Regs.set_same .., rfl, rfl, rfl, rfl, rfl⟩
  | sext x d =>
    have h := Option.some.inj seed
    have hx : cs.frame.regs x = some ⟨.i32, (xreg 0 s).setWidth 32⟩ := by rw [← h]; simp
    let a := write cs tail d ⟨.i64, sxtw (xreg 0 s)⟩
    refine ⟨a, take_step (step_sx hb hx), rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp [a, write, Setup.ptr, Setup.addr, Addr.eval, Profile.baseAddr]
  | indexed x y e a l d k =>
    obtain ⟨hxy, hxe, hal⟩ := hf
    have h := Option.some.inj seed
    have hx : cs.frame.regs x = some ⟨.i64, xreg 0 s⟩ := by rw [← h]; simp [hxy]
    have hy : cs.frame.regs y = some ⟨.i32, (xreg 1 s).setWidth 32⟩ := by rw [← h]; simp
    let u := write cs (addStmt a x e :: icon l k :: addStmt d a l :: tail) e ⟨.i64, sxtw (xreg 1 s)⟩
    let v := write u (icon l k :: addStmt d a l :: tail) a ⟨.i64, Profile.sum.baseAddr s⟩
    let w := write v (addStmt d a l :: tail) l ⟨.i64, k⟩
    let z := write w tail d ⟨.i64, Profile.sum.baseAddr s + k⟩
    have hU : u.frame.regs x = some ⟨.i64, xreg 0 s⟩ := by simpa [u, write, hxe] using hx
    have hW : w.frame.regs a = some ⟨.i64, Profile.sum.baseAddr s⟩ := by simp [w, v, write, hal]
    have hs : Clif.runLoop env p (fuel + 4) cs = Clif.runLoop env p fuel z := by
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by omega, take_step (next := u) (step_sx hb hy),
        take_step (next := v) (step_add rfl hU (Clif.Regs.set_same ..)), take_step (next := w) (step_icon rfl),
        take_step (next := z) (step_add rfl hW (Clif.Regs.set_same ..))]
    exact ⟨z, hs, rfl, Clif.Regs.set_same .., rfl, rfl, rfl, rfl, rfl⟩

private theorem offset_address (x : BitVec 64) (d : Int) :
    Clif.effAddr ⟨.i64, x⟩ d = (x + BitVec.ofInt 64 d).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, Clif.effAddr]
  change ((↑x.toNat + d) % (2 ^ 64 : Int)).toNat = _
  omega

def OutcomeAt (a : Addr) (s : Arm.ArmState) (m : Clif.Mem) : Clif.Outcome → Prop
  | .returned vs m' => ∃ bits : BitVec 128, m.load flags (a.eval s).toNat 16 128 = .ok bits ∧
      (∃ post, m.store flags (a.eval s).toNat 16 bits = .ok post ∧ m' = post.leave) ∧ vs = [⟨.i128, bits⟩]
  | .trapped c => c = .heapOob ∧ m.valid (a.eval s).toNat 16 = false
  | .stuck _ | .outOfFuel => True

private theorem access_run {env : Clif.Env} {p : Clif.Program} {cs : Clif.State} {s : Arm.ArmState}
    {g : Addr} {ptr d : Id} {off : Int} (hd : d ≠ ptr) (hb : cs.frame.body = access ptr d off)
    (ht : cs.frame.term = .ret [d]) (hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128])
    (hc : cs.callers = []) (hl : cs.frame.slots = [])
    (hp : cs.frame.regs ptr = some ⟨.i64, g.eval s⟩) (fuel : Nat) :
    OutcomeAt (g.disp (BitVec.ofInt 64 off)) s cs.mem (Clif.runLoop env p fuel cs) := by
  let A := (g.disp (BitVec.ofInt 64 off)).eval s |>.toNat
  have hA : Clif.effAddr ⟨.i64, g.eval s⟩ off = A := by
    change _ = ((g.disp (BitVec.ofInt 64 off)).eval s).toNat
    rw [offset_address, Addr.disp_eval]
  have hload : Clif.step env p cs = Clif.StepResult.ofRes (cs.mem.load flags A 16 128) (fun bits =>
      .next (write cs [⟨[], .store .store .i128 flags d ptr off⟩] d ⟨.i128, bits⟩)) := by
    simp [Clif.step, hb, access, Clif.evalInst, Clif.Frame.get, hp, Clif.Res.ofOption, bind, Clif.Res.bind,
      Clif.LoadOp.size, Clif.LoadOp.signed, Clif.Ty.bytes, Clif.Ty.width, hA]
    cases cs.mem.load flags A 16 128 <;> simp [Clif.continueWith, write]
  cases fuel with
  | zero => trivial
  | succ fuel =>
    rw [Clif.runLoop_succ, hload]
    cases hm : cs.mem.load flags A 16 128 with
    | stuck _ => trivial
    | trap c =>
      obtain ⟨hv, code⟩ := Clif.Mem.load_trap hm
      exact ⟨Option.some.inj code.symm, hv⟩
    | ok bits =>
      have hv : cs.mem.valid A 16 = true := by
        unfold Clif.Mem.load at hm
        obtain ⟨_, h, _⟩ := res_bind_eq_ok hm
        exact checkAccess_ok h
      let u := write cs [⟨[], .store .store .i128 flags d ptr off⟩] d ⟨.i128, bits⟩
      change OutcomeAt _ s _ (Clif.runLoop env p fuel u)
      have hget : u.frame.regs ptr = some ⟨.i64, g.eval s⟩ := by simp [u, write, Ne.symm hd, hp]
      let finish (m : Clif.Mem) : Clif.State := {u with frame := {u.frame with body := []}, mem := m}
      have hstore : Clif.step env p u = Clif.StepResult.ofRes (cs.mem.store flags A 16 bits)
          (fun m => .next (finish m)) := by
        have hb' : u.frame.body = [⟨[], .store .store .i128 flags d ptr off⟩] := rfl
        have hx : u.frame.regs d = some ⟨.i128, bits⟩ := Clif.Regs.set_same ..
        simp [Clif.step, hb', Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, hget, hx, Clif.Val.as?,
          Clif.Res.ofOption, bind, Clif.Res.bind, Clif.StoreOp.size, Clif.Ty.bytes, Clif.Ty.width, hA]
        change Clif.StepResult.ofRes _ _ = _
        cases he : cs.mem.store flags A 16 bits <;> simp [Clif.continueWith, finish, u, write, he]
      cases fuel with
      | zero => trivial
      | succ fuel =>
        rw [Clif.runLoop_succ, hstore]
        cases hm' : cs.mem.store flags A 16 bits with
        | trap c =>
          have hn := (Clif.Mem.store_trap hm').1
          rw [hv] at hn
          cases hn
        | stuck _ => trivial
        | ok m =>
          change OutcomeAt _ s _ (Clif.runLoop env p (fuel : Nat) (finish m))
          cases fuel with
          | zero => trivial
          | succ fuel =>
            have hret : Clif.step env p (finish m) = .done [⟨.i128, bits⟩] m.leave := by
              simp [finish, u, write, Clif.step, ht, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
                Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
                hl, hc, Clif.Mem.free]
              exact congrArg Clif.Mem.leave (by cases m; simp)
            rw [Clif.runLoop_succ, hret]
            exact ⟨bits, hm, ⟨m, hm', rfl⟩, rfl⟩

theorem Source.run {f : Clif.Function} (q : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entry : ClifEntry f (q.addr.profile.args s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    OutcomeAt q.addr s cs.mem (Clif.runLoop env p (fuel + q.setup.code.length) cs) := by
  obtain ⟨b, hb, body, term, _, hregs⟩ := entry.entry
  have eq : b = q.block := by simpa [Clif.Function.entry?, q.entry] using hb.symm
  subst b
  rw [q.params] at hregs
  obtain ⟨u, run, ub, up, ut, uf, ul, uc, um⟩ := Setup.run q.fresh (body.trans q.body) hregs fuel
  rw [run, ← um]
  have hr : Clif.AbiParam.tys u.frame.func.sig.returns = [.i128] := by rw [uf, entry.func, q.sigRet]; rfl
  have hslots : cs.frame.slots = [] := by simpa [q.slots] using entry.slotIds
  exact access_run q.distinct ub (ut.trans (term.trans q.term)) hr (uc.trans entry.callers) (ul.trans hslots) up fuel

end E2E.I128Amodes
