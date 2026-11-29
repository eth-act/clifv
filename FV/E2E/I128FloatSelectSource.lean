import FV.E2E.I128SelectSource

namespace E2E.I128FloatSelect
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

inductive FloatWidth where | single | double
  deriving DecidableEq

def FloatWidth.ty : FloatWidth → Clif.Ty | .single => .f32 | .double => .f64

def FloatWidth.ofTy : Clif.Ty → Option FloatWidth
  | .f32 => some .single | .f64 => some .double | _ => none

def FloatWidth.size : FloatWidth → ScalarSize | .single => .size32 | .double => .size64

def FloatWidth.bits (w : FloatWidth) (r : BitVec 5) (s : Arm.ArmState) : BitVec w.ty.width :=
  Arm.read_sfp w.ty.width r s

def FloatWidth.read (w : FloatWidth) (r : BitVec 5) (s : Arm.ArmState) : Clif.Val := ⟨w.ty, w.bits r s⟩

def FloatWidth.equal (w : FloatWidth) (s : Arm.ArmState) : Bool :=
  (Clif.FSem.fcmp .eq w.ty (w.bits 0#5 s) (w.bits 0#5 s)).getD false

inductive Kind where
  | fcmp (w : FloatWidth)
  | icmp (w : FloatWidth) (cc : Clif.IntCC) (imm : Nat)

def Kind.valid : Kind → Prop
  | .fcmp _ => True
  | .icmp _ _ imm => imm < 4096

instance (k : Kind) : Decidable k.valid := by cases k <;> unfold Kind.valid <;> infer_instance

def Kind.input : Kind → Clif.Ty | .fcmp w => w.ty | .icmp .. => .i128

def Kind.output : Kind → Clif.Ty | .fcmp _ => .i128 | .icmp w .. => w.ty

def Kind.args (k : Kind) (s : Arm.ArmState) : List Clif.Val :=
  match k with
  | .fcmp w => [w.read 0#5 s, Width.w128.read 0 s, Width.w128.read 2 s]
  | .icmp w .. => [Width.w128.read 0 s, w.read 0#5 s, w.read 1#5 s]

def Kind.readOut (k : Kind) (s : Arm.ArmState) : Clif.Val :=
  match k with
  | .fcmp _ => Width.w128.read 0 s
  | .icmp w .. => w.read 0#5 s

def Kind.result (k : Kind) (s : Arm.ArmState) : Clif.Val :=
  ⟨k.output, match k with
    | .fcmp w => if w.equal s then Width.w128.bits 0 s else Width.w128.bits 2 s
    | .icmp w cc imm => if (I128Select.Predicate.immediate cc imm).eval .w128 s then w.bits 0#5 s else w.bits 1#5 s⟩

def Kind.stmts (k : Kind) (c x y l e q d : Clif.ValueId) : List Clif.Stmt :=
  match k with
  | .fcmp w => [⟨[q], .float (.fcmp .eq) w.ty [c, c]⟩, ⟨[d], .select .i128 q x y⟩]
  | .icmp w cc imm =>
    [⟨[l], .iconst .i64 (BitVec.ofNat 64 imm)⟩, ⟨[e], .extend .uextend .i128 l⟩,
      ⟨[q], .icmp cc .i128 c e⟩, ⟨[d], .select w.ty q x y⟩]

def Kind.fuel : Kind → Nat | .fcmp _ => 3 | .icmp .. => 5

def Kind.ids (k : Kind) (c x y l e q d : Clif.ValueId) : List Clif.ValueId :=
  match k with
  | .fcmp _ => [c,x,y,q,d]
  | .icmp .. => [c,x,y,l,e,q,d]

structure Source (f : Clif.Function) where
  kind : Kind
  valid : kind.valid
  block : Clif.Block
  c : Clif.ValueId
  x : Clif.ValueId
  y : Clif.ValueId
  lit : Clif.ValueId
  ext : Clif.ValueId
  cmp : Clif.ValueId
  dst : Clif.ValueId
  distinct : (kind.ids c x y lit ext cmp dst).Nodup
  blocks : f.blocks = [block]
  params : block.params = [(c,kind.input),(x,kind.output),(y,kind.output)]
  body : block.body = kind.stmts c x y lit ext cmp dst
  ret : block.term = .ret [dst]
  slots : f.slots = []
  signature : f.sig.params = [{ty := kind.input}, {ty := kind.output}, {ty := kind.output}] ∧
    f.sig.returns = [{ty := kind.output}]

private def parse (body : List Clif.Stmt) : Option (Kind × Clif.ValueId × Clif.ValueId × Clif.ValueId × Clif.ValueId) := do
  match body with
  | [⟨[q], .float (.fcmp .eq) ty [_, _]⟩, ⟨[d], .select .i128 ..⟩] =>
    let w ← FloatWidth.ofTy ty
    some (.fcmp w, 0, 0, q, d)
  | [⟨[l], .iconst .i64 k⟩, ⟨[e], .extend .uextend .i128 _⟩, ⟨[q], .icmp cc .i128 ..⟩, ⟨[d], .select ty ..⟩] =>
    let w ← FloatWidth.ofTy ty
    some (.icmp w cc k.toNat, l, e, q, d)
  | _ => none

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(c,_),(x,_),(y,_)] := b.params | none
  let (k,l,e,q,d) ← parse b.body
  if h : k.valid ∧ (k.ids c x y l e q d).Nodup ∧ f.blocks = [b] ∧
      b.params = [(c,k.input),(x,k.output),(y,k.output)] ∧ b.body = k.stmts c x y l e q d ∧ b.term = .ret [d] ∧
      f.slots = [] ∧ f.sig.params = [{ty := k.input},{ty := k.output},{ty := k.output}] ∧
      f.sig.returns = [{ty := k.output}] then
    let ⟨hv,hd,hb,hp,hi,ht,hs,ha,hr⟩ := h
    some ⟨k,hv,b,c,x,y,l,e,q,d,hd,hb,hp,hi,ht,hs,ha,hr⟩
  else none

private theorem boolVal (b : Bool) : Clif.Val.ofBool b = ⟨.i8, Clif.Sem.bool8 b⟩ := rfl

private theorem truth_bool8 (b : Bool) : Clif.Sem.truthy (Clif.Sem.bool8 b) = b := by cases b <;> rfl

theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f (a.kind.args s) cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + a.kind.fuel) cs = .returned [a.kind.result s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have he : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [a.kind.output] := by
    rw [entered.func, a.signature.2]; rfl
  have hm := congrArg Clif.Mem.leave (show cs.mem.free [] = cs.mem by cases cs.mem; simp [Clif.Mem.free])
  obtain ⟨k,_,_,c,x,y,l,e,q,d,hd,_,_,hi,ht,_,_⟩ := a
  cases k with
  | fcmp w =>
    have regs : cs.frame.regs = ((Clif.Regs.empty.set c (w.read 0#5 s)).set x (Width.w128.read 0 s)).set
        y (Width.w128.read 2 s) := (Option.some.inj hregs).symm
    simp only [Kind.ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hd
    obtain ⟨⟨hcx,hcy,hcq,_⟩,⟨hxy,hxq,_⟩,⟨hyq,_⟩,_⟩ := hd
    cases w <;> simp [Clif.runLoop_succ, Clif.step, hbody, hi, Kind.stmts, Clif.evalInst,
      Clif.evalFloat, Clif.Val.at, boolVal, Clif.FSem.fcmp, Clif.Frame.get, Clif.Frame.getAs, Clif.Val.as?,
      Clif.Frame.getMany, Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.continueWith, regs, FloatWidth.ty,
      FloatWidth.read, FloatWidth.bits, Width.read, Width.bits, Width.ty, hcx,hcy,hcq,hxy,hxq,hyq,
      Kind.fuel, Kind.result, FloatWidth.equal,
      Clif.Sem.select, truth_bool8, Clif.checkTys, Clif.Res.check, Clif.stepTerm, Clif.returnValues,
      Kind.output, Clif.Ty.width, hterm, ht, hs, hr, hm, entered.callers] <;> rfl
  | icmp w cc imm =>
    have regs : cs.frame.regs = ((Clif.Regs.empty.set c (Width.w128.read 0 s)).set x (w.read 0#5 s)).set
        y (w.read 1#5 s) := (Option.some.inj hregs).symm
    simp only [Kind.ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hd
    obtain ⟨⟨hcx,hcy,hcl,hce,hcq,_⟩,⟨hxy,hxl,hxe,hxq,_⟩,⟨hyl,hye,hyq,_⟩,_,_,_⟩ := hd
    cases w <;> simp [Clif.runLoop_succ, Clif.step, hbody, hi, Kind.stmts, Clif.evalInst, Clif.Frame.get,
      Clif.Frame.getAs, Clif.Val.as?, Clif.Frame.getMany, Clif.Res.ofOption, bind, Clif.Res.bind, pure,
      Clif.continueWith, regs, FloatWidth.ty, FloatWidth.read, Width.read, Width.ty, Kind.output, Clif.Ty.width,
      hcx,hcy,hcl,hce,hcq,hxy,hxl,hxe,hxq,hyl,hye,hyq, Kind.fuel, Kind.result, I128Select.Predicate.eval,
      I128Select.literal, Clif.Sem.icmp, Clif.Sem.uextend, Clif.Sem.select, truth_bool8, Clif.checkTys,
      Clif.Res.check, Clif.stepTerm, Clif.returnValues, hterm, ht, hs, hr, hm, entered.callers] <;> rfl

end E2E.I128FloatSelect
