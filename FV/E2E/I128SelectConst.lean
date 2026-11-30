import FV.E2E.I128SelectArm

namespace E2E.I128SelectConst
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

def arguments (s : Arm.ArmState) : List Clif.Val := [Width.w64.read 0 s, Width.w64.read 1 s]

def result (a b : BitVec 32) (s : Arm.ArmState) : Clif.Val :=
  ⟨.i32, Clif.Sem.select (xreg 1 s ++ xreg 0 s) a b⟩

private def stmts (a b : BitVec 32) (x y c l r d : Clif.ValueId) : List Clif.Stmt :=
  [⟨[c], .iconcat .i64 x y⟩, ⟨[l], .iconst .i32 a⟩, ⟨[r], .iconst .i32 b⟩, ⟨[d], .select .i32 c l r⟩]

structure Source (f : Clif.Function) where
  left : BitVec 32
  right : BitVec 32
  small : left.toNat < 65536 ∧ right.toNat < 65536
  block : Clif.Block
  x : Clif.ValueId
  y : Clif.ValueId
  c : Clif.ValueId
  l : Clif.ValueId
  r : Clif.ValueId
  d : Clif.ValueId
  distinct : [x,y,c,l,r,d].Nodup
  blocks : f.blocks = [block]
  params : block.params = [(x,.i64),(y,.i64)]
  body : block.body = stmts left right x y c l r d
  ret : block.term = .ret [d]
  slots : f.slots = []
  signature : f.sig.params = [{ty := .i64}, {ty := .i64}] ∧ f.sig.returns = [{ty := .i32}]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x,.i64),(y,.i64)] := b.params | none
  let [⟨[c], .iconcat .i64 ..⟩, ⟨[l], .iconst .i32 a⟩, ⟨[r], .iconst .i32 z⟩,
       ⟨[d], .select .i32 ..⟩] := b.body | none
  if h : (a.toNat < 65536 ∧ z.toNat < 65536) ∧ [x,y,c,l,r,d].Nodup ∧ f.blocks = [b] ∧
      b.params = [(x,.i64),(y,.i64)] ∧ b.body = stmts a z x y c l r d ∧ b.term = .ret [d] ∧
      f.slots = [] ∧ f.sig.params = [{ty := .i64},{ty := .i64}] ∧ f.sig.returns = [{ty := .i32}] then
    let ⟨hc,hn,hb,hp,hi,ht,hs,ha,hr⟩ := h
    some ⟨a,z,hc,b,x,y,c,l,r,d,hn,hb,hp,hi,ht,hs,ha,hr⟩
  else none

private theorem Source.run {f : Clif.Function} (a : Source f) {s : Arm.ArmState} {cs : Clif.State}
    (entered : ClifEntry f (arguments s) cs) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 5) cs = .returned [result a.left a.right s] cs.mem.leave := by
  obtain ⟨b,hb,hbody,hterm,_,hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = (Clif.Regs.empty.set a.x (Width.w64.read 0 s)).set
      a.y (Width.w64.read 1 s) := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i32] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  have hd := a.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at hd
  obtain ⟨⟨hxy,_⟩,_,⟨hcl,hcr,_⟩,⟨hlr,_⟩,_⟩ := hd
  simp [Clif.runLoop_succ, Clif.step, hbody, a.body, stmts, Clif.evalInst, Clif.Frame.get,
    Clif.Frame.getAs, Clif.Val.as?, Width.read, Width.bits, Width.ty, regs, Clif.Res.ofOption, bind,
    Clif.Res.bind, pure, Clif.continueWith, Clif.Sem.iconcat, Clif.Ty.double?, hxy,hcl,hcr,hlr,
    hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany, Clif.returnValues, hr, Clif.checkTys, hs, hm,
    entered.callers,result] <;> rfl

def code (a b : BitVec 32) : List Line :=
  [.ins (movWZ 6 a.toNat), .ins (movWZ 7 b.toNat), .ins (orr 5), .ins (I128Select.subZero 5), .ins (csel 0 6 7 .ne)]

private theorem linesOk (a b : BitVec 32) : ∀ ln ∈ code a b, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  simp only [code, List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,_,rfl,rfl⟩

private theorem codeSteps (e : Env) (s : Arm.ArmState) (a b : BitVec 32)
    (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    ∃ t, StepsOk e (code a b) s t ∧ Keeps s t ∧ Width.w32.read 0 t = result a b s := by
  let a64 := BitVec.ofNat 64 a.toNat
  let b64 := BitVec.ofNat 64 b.toNat
  let u := put 6 a64 s
  let v := put 7 b64 u
  let word := xreg 0 s ||| xreg 1 s
  let w := put 5 word v
  let ps := cmpPS true word 0
  let z := withFlags w ps
  have m6 := movWZ_steps e s 6 a.toNat ha
  have m7 := movWZ_steps {e with pc := e.pc+4} u 7 b.toNat hb
  have hOr := orr_steps {e with pc := e.pc+8} v 5
  have v0 : xreg 0 v = xreg 0 s := (put_other (q := 0) (by decide) b64 u).trans (put_other (by decide) a64 s)
  have v1 : xreg 1 v = xreg 1 s := (put_other (q := 1) (by decide) b64 u).trans (put_other (by decide) a64 s)
  rw [v0,v1] at hOr
  have hFlag := I128Select.subZero_steps {e with pc := e.pc+12} w 5
  rw [put_same 5 word v] at hFlag
  have e6 : xreg 6 z = a64 := (flags_reg w ps 6).trans ((put_other (q := 6) (by decide) word v).trans
    ((put_other (q := 6) (by decide) b64 u).trans (put_same 6 a64 s)))
  have e7 : xreg 7 z = b64 := (flags_reg w ps 7).trans ((put_other (q := 7) (by decide) word v).trans (put_same 7 b64 u))
  have ec : Arm.ConditionHolds Cond.ne.bits z = Clif.Sem.truthy (xreg 1 s ++ xreg 0 s) :=
    (cmpTruth_ne w true word).trans (pair_truth _ _)
  let test := Clif.Sem.truthy (xreg 1 s ++ xreg 0 s)
  let vv := if test then a64 else b64
  let t := put 0 vv z
  have hs := csel_steps {e with pc := e.pc+16} z 0 6 7 .ne
  change StepsOk _ _ z (put 0 (if Arm.ConditionHolds Cond.ne.bits z then xreg 6 z else xreg 7 z) z) at hs
  rw [ec,e6,e7] at hs
  have h0 := StepsOk.append m6 m7
  have h1 := StepsOk.append h0 hOr
  have h2 := StepsOk.append h1 hFlag
  have h3 := StepsOk.append h2 hs
  refine ⟨t,h3,((((put_keeps 6 a64 s).trans (put_keeps 7 b64 u)).trans (put_keeps 5 word v)).trans
    (keeps_flags w ps)).trans (put_keeps 0 vv z),?_⟩
  simp only [Width.read, Width.bits, show xreg 0 t = vv from put_same 0 vv z]
  change (⟨.i32,vv.setWidth 32⟩ : Clif.Val) = ⟨.i32, if test then a else b⟩
  dsimp only [vv]
  cases test <;> simp [a64,b64,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),BitVec.ofNat_toNat,BitVec.setWidth_eq]

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (code source.left source.right ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (code a.left a.right ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a,l,b,hb,h,hc.1,hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_select_const {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) 6 s
    Clif.runLoop env p (fuel + 5) cs = .returned [Width.w32.read 0 final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret,mem,program,he⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (linesOk a.source.left a.source.right)
    (fun e => codeSteps e s a.source.left a.source.right a.source.small.1 a.source.small.2)
    (good := fun t => Width.w32.read 0 t = result a.source.left a.source.right s)
    (fun _ h => by rw [Width.read_pc]; exact h)
  change Width.w32.read 0 (runX (ArmStepX X H fa) 6 s) = result a.source.left a.source.right s at he
  change (runX (ArmStepX X H fa) 6 s).mem = s.mem at mem
  rw [he]
  refine ⟨a.source.run entered env p fuel,ret,mem,program,?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128SelectConst
