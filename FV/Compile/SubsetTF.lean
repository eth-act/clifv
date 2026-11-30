import FV.Compile.SubsetTC
import FV.Compile.FmaNegYFree

/-!
# The typed scope with the proven float operations (S11f, #35)

`Compile.functionETCF f`: the scope with typed direct `try_call`s (`functionETC`) whose
statements may also be the S11f float operations whose `lower` roots are proven over float-capable
contexts: the arithmetic and rounding of `fArithET` (`fadd`/`fsub`/`fmul`/`fdiv`/`fmin`/`fmax`,
`sqrt`/`fneg`/`fabs`/`fpromote`/`fdemote`, `ceil`/`floor`/`trunc`/`nearest`), the conversions
of `fCvtET` (`fcvt_from_{u,s}int` to `f32`/`f64`, the saturating `fcvt_to_{u,s}int_sat` to
`i32`/`i64`; `Backend.fCvtOpcode`/`Backend.fCvtTyOk`, the types `instData` admits) and the scalar
comparisons of `fCmpET` (`fcmp` of two `f32`/`f64` operands with an `i8` result, at the
conditions `Backend.fccOk` that `instData` admits: not `one`/`ueq`). The trapping
`fcvt_to_{u,s}int` stay outside (cg_clif never emits them). The operand of an `fcvt_from_*` is an
integer position (`intOperandsF`); the operands of an `fcmp` are float positions.

`functionETC`, `functionET` and their theorems are unchanged; `functionETCF_of_functionETC`:
every function of the scope with typed `try_call`s is in this one.

S11g (#1015): the `call` statements of `functionETCF` may also take and return `f32`/`f64`. The
conjunct `callsE` (every `call`'s callee has an integer signature) is dropped, and a `call`'s
arguments are not integer positions (`intOperandsFC`): they are passed in their values' classes
(x0..x7 / v0..v7, then the stack; `Backend.Proof.IselCtlCallF`), as a direct `try_call`'s.

#1002 part 2: the statements of `functionETCF` may also be an `f64const` whose bits need the
literal pool (`instETFL`: `instETF` or any `f64const`; `instETF`'s `f64const`s are
`f64PoolFree`). Cranelift loads such a constant with `ldr d, <literal>` from the function's
constant pool (`constant_f64`'s last rule, `emit_u64_le_const`); its `lower` root is proven over
the contexts of `InstScopeTFL` (`Backend.Proof.lowerRulesCorrectTL_program`). `instETF`,
`functionETF` and the float scope's theorems (`LowerScopeTF`, #1002 part 1's
`E2E.noPoolB_lowerTF`) are unchanged.

#35: the statements of `functionETCF` may also be an `fcopysign` (`fCopysignET`) or an `fma`
(`fFmaET`) at `f32`/`f64` (`instETFLO`). Cranelift lowers them with `ushr` + `sli`
(`fcopy_sign`'s scalar rule) and with `fmadd`/`fmsub`/`fnmadd`/`fnmsub` (`fpu_rrrr`); their
`lower` roots are proven over float-capable contexts (`Backend.Proof.lowerRulesCorrectCS_program`,
`Backend.Proof.lowerRulesCorrectFM_program`), and the validator checks the scope
`InstScopeTFLO` (`Backend.Proof.Driver.instScopeOkFLO`). `instETFL` and its theorems are
unchanged.
-/

namespace Compile

open Clif

/-- The S11f-cvt conversions whose `lower` roots are proven (`Backend.Proof.IselFloatCvt`):
one operand, an opcode of `Backend.fCvtOpcode`, at a type of `Backend.fCvtTyOk`. -/
def fCvtET : Inst → Bool
  | .float op ty [_] => (Backend.fCvtOpcode op).isSome && Backend.fCvtTyOk op ty
  | _ => false

/-- The S11f scalar comparisons whose `lower` root is proven (`rule_lower_2176`,
`Backend.Proof.IselFloatCmp`): `fcmp` of two operands at `f32`/`f64` (the operands' type; the
result is an `i8`), at a condition of `Backend.fccOk` (the conditions `instData` admits). -/
def fCmpET : Inst → Bool
  | .float (.fcmp cc) ty [_, _] => ty.isArithFloat && Backend.fccOk cc
  | _ => false

/-- **The instructions of the typed scope with the proven float operations**: `instET`, the
arithmetic and rounding (`fArithET`), the conversions (`fCvtET`) and the scalar comparisons
(`fCmpET`). -/
def instETF (i : Inst) : Bool := instETA i || fCvtET i || fCmpET i

theorem instETF_of_instETA {i : Inst} (h : instETA i = true) : instETF i = true := by
  simp [instETF, h]

theorem instETF_of_instET {i : Inst} (h : instET i = true) : instETF i = true :=
  instETF_of_instETA (instETA_of_instET h)

/-- An `f64const` (any bits: one that needs the literal pool among them, #1002 part 2). -/
def f64ConstET : Inst → Bool
  | .iconst ty _ => ty == .f64
  | _ => false

/-- **The instructions of the typed scope with the proven float operations and the literal
pool** (#1002 part 2): `instETF` or an `f64const` of any bits. -/
def instETFL (i : Inst) : Bool := instETF i || f64ConstET i

theorem instETFL_of_instETF {i : Inst} (h : instETF i = true) : instETFL i = true := by
  simp [instETFL, h]

/-- #35: an `fcopysign` of two operands at `f32`/`f64` (`instData` admits these; the root
`rule_lower_685` is `Backend.Proof.lowerRulesCorrectCS_program`). -/
def fCopysignET : Inst → Bool
  | .float .fcopysign ty [_, _] => ty.isArithFloat
  | _ => false

/-- #35: an `fma` of three operands at `f32`/`f64` (`instData` admits these; the roots
`rule_lower_608`/`rule_lower_609` are `Backend.Proof.lowerRulesCorrectFM_program`). -/
def fFmaET : Inst → Bool
  | .float .fma ty [_, _, _] => ty.isArithFloat
  | _ => false

/-- **The instructions of the typed scope with the proven float operations, the literal pool,
`fcopysign` and `fma`** (#35): `instETFL`, an `fCopysignET` or an `fFmaET`. -/
def instETFLO (i : Inst) : Bool := instETFL i || fCopysignET i || fFmaET i

theorem instETFLO_of_instETFL {i : Inst} (h : instETFL i = true) : instETFLO i = true := by
  simp [instETFLO, h]

/-- An `fma` is not in `instETFL`. -/
theorem instETFL_fma (ty : Ty) (x y z : ValueId) : instETFL (.float .fma ty [x, y, z]) = false := by
  simp [instETFL, instETF, instETA, instET, instE, fArithET, fCvtET, fCmpET, f64ConstET]

/-- **A function whose statements are in `instETFL` has no `fma`**, so `fmaNegYFree` holds. -/
theorem fmaNegYFree_of_instETFL {f : Function}
    (h : ∀ b ∈ f.blocks, ∀ s ∈ b.body, instETFL s.inst = true) : fmaNegYFree f = true := by
  simp only [fmaNegYFree, List.all_eq_true]
  intro b hb s hs
  have h1 := h b hb s hs
  split
  · rename_i ty x y z he
    rw [he, instETFL_fma] at h1
    cases h1
  · rfl

/-- The operands in integer positions with the conversions: an `fcvt_from_*`'s operand is an
integer (the CLIF verifier's typing). -/
def intOperandsF : Inst → List Nat
  | .float .fcvtFromUint _ [x] | .float .fcvtFromSint _ [x] => [x]
  | i => intOperands i

/-- `intOperandsF` is `intOperands` on the typed movement scope. -/
theorem intOperandsF_eq {i : Inst} (h : instET i = true) : intOperandsF i = intOperands i := by
  cases i with
  | float op ty args => simp [instET, instE] at h
  | _ => rfl

/-- The operands in integer positions with float calls (S11g): `intOperandsF` without a `call`'s
arguments, which are passed in their values' classes. -/
def intOperandsFC : Inst → List Nat
  | .call _ _ => []
  | i => intOperandsF i

theorem intOperandsFC_sub {i : Inst} {x : Nat} (h : x ∈ intOperandsFC i) : x ∈ intOperandsF i := by
  cases i <;> simp_all [intOperandsFC]

/-- A signature whose parameters and returns are integers (`Backend.sigIntB`). -/
def sigIntC (s : Signature) : Bool :=
  s.params.all (·.ty.isInt) && s.returns.all (·.ty.isInt)

/-- The terminator operands in integer positions with typed `try_call_indirect`s (#419 slice 3):
`termIntOperandsC`, and only the callee of a `try_call_indirect` whose declared signature is not
an integer one (its arguments are passed in their values' classes). -/
def termIntOperandsCF (f : Function) : Terminator → List Nat
  | .tryCallIndirect c args et =>
    match f.sigDecls.lookup et.sig with
    | some s => if sigIntC s then c :: args else [c]
    | none => c :: args
  | t => termIntOperandsC t

theorem termIntOperandsCF_sub (f : Function) (t : Terminator) :
    ∀ x ∈ termIntOperandsCF f t, x ∈ termIntOperandsC t := by
  intro x hx
  cases t with
  | tryCallIndirect c args et =>
    simp only [termIntOperandsCF] at hx
    simp only [termIntOperandsC, termIntOperands]
    split at hx
    · split at hx
      · exact hx
      · simp only [List.mem_singleton] at hx; simp [hx]
    · exact hx
  | _ => exact hx

/-- `opsTypedTC` with `intOperandsFC` (S11g: it was `intOperandsF`, which lists a `call`'s
arguments) and `termIntOperandsCF` (#419 slice 3: it was `termIntOperandsC`, which lists the
arguments of every `try_call_indirect`). -/
def opsTypedTCF (f : Function) : Bool :=
  let fd := floatDefs f
  f.blocks.all fun b =>
    b.body.all (fun s => (intOperandsFC s.inst).all fun x => !fd.contains x) &&
      (termIntOperandsCF f b.term).all fun x => !fd.contains x

/-- **The typed scope with the proven float operations and float calls** (`functionETC` with
`instETF`; S11g: without `callsE`, a `call`'s arguments in their classes, `opsTypedTCF`; #1002
part 2: `instETFL`, an `f64const` from the literal pool among the statements; #35: `instETFLO`,
`fcopysign` and `fma` among them, no `fma` with an `fneg`-defined second operand,
`fmaNegYFree`). -/
def functionETCF (f : Function) : Bool :=
  sigET f.sig && f.globals.all (globalE ·.2) && f.externs.all (sigET ·.2.sig) &&
    f.blocks.all (fun b =>
      b.params.all (tyM ·.2) && b.body.all (instETFLO ·.inst) && termE b.term) &&
    opsTypedTCF f && edgeClassOk f && fmaNegYFree f

/-- **The scope with typed `try_call`s is in the scope with the float operations.** -/
theorem functionETCF_of_functionETC {f : Function} (h : functionETC f = true) :
    functionETCF f = true := by
  simp only [functionETC, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hg⟩, hx⟩, -⟩, hb⟩, ho⟩, he⟩ := h
  simp only [functionETCF, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hs, hg⟩, hx⟩, fun b hb' => ?_⟩, ?_⟩, he⟩, ?_⟩
  · obtain ⟨⟨hp, hi⟩, ht⟩ := hb b hb'
    exact ⟨⟨hp, fun s hs' => instETFLO_of_instETFL (instETFL_of_instETF (instETF_of_instET
      (hi s hs')))⟩, ht⟩
  · simp only [opsTypedTC, opsTypedTCF, Bool.and_eq_true, List.all_eq_true] at ho ⊢
    intro b hb'
    refine ⟨fun s hs' x hx => ?_, fun x hx => (ho b hb').2 x (termIntOperandsCF_sub f _ x hx)⟩
    have hx' := intOperandsFC_sub hx
    rw [intOperandsF_eq ((hb b hb').1.2 s hs')] at hx'
    exact (ho b hb').1 s hs' x hx'
  · exact fmaNegYFree_of_instETFL fun b hb' s hs' =>
      instETFL_of_instETF (instETF_of_instET ((hb b hb').1.2 s hs'))

/-- The scope's `fma`s have no `fneg`-defined second operand (`functionETCF`'s last conjunct). -/
theorem fmaNegYFree_of_functionETCF {f : Function} (h : functionETCF f = true) :
    fmaNegYFree f = true := by
  simp only [functionETCF, Bool.and_eq_true] at h
  exact h.2

end Compile
