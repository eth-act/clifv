import FV.Opt.Proof.RuleIntSplit
import FV.Opt.Proof.RuleRestEmbedSshr
import FV.Opt.Proof.RuleRestEmbedRotl
import FV.Opt.Proof.RuleRestEmbedRotr

/-!
# `all_zero` at a float type

`all_zero ty` has `$F16`/`$F32`/`$F64`/`$F128` arms besides `ty_int`. Matching a presented type
`CTy.ofClif t` against them is `t.isFloat && b == t.width` (`CTy.ofClif_beq_float`); these
`opt_monad` facts evaluate it at an integer type (concrete, or a variable with an `isInt`
hypothesis from `opt_split_int`) and at a float variable. The `$F32`/`$F64` arms call
`f32_from_uint`/`f64_from_uint`, which the interpreter does not model: the evaluation aborts.
-/

namespace Opt.Proof

open Isle Isle.Opt Clif

@[opt_monad] theorem tyInt_ofClif_vector (s : VShape) :
    Rust.tyInt (CTy.ofClif (.vec s)) = none := rfl

@[opt_monad] theorem ty_isFloat_vector (s : VShape) :
    (Ty.vec s).isFloat = false := rfl

@[opt_monad] theorem ty_isFloat_of_isInt {t : Ty} (h : t.isInt = true) : t.isFloat = false := by
  cases t <;> simp_all

@[opt_monad] theorem ty_isFloat_of_not_isInt {t : Ty} (h : ¬t.isInt = true)
    (hv : t.isVec = false) :
    t.isFloat = true := by
  cases t <;> simp_all

/-- Restated for `f16` (#35): `f16` is not an integer and has width 16, so the arm `$F16` is
excluded only at the other float types (`ty_width_ne_16_of_not_isInt_old_false`). -/
@[opt_monad] theorem ty_width_ne_16_of_not_isInt {t : Ty} (h : ¬t.isInt = true) (h16 : t ≠ .f16) :
    (16 == t.width) = false := by
  cases t <;> simp_all [Ty.width]

/-- The statement of `ty_width_ne_16_of_not_isInt` before `f16` is false: `f16`. -/
theorem ty_width_ne_16_of_not_isInt_old_false :
    ¬ ∀ t : Ty, ¬t.isInt = true → (16 == t.width) = false := fun h =>
  absurd (h .f16 (by decide)) (by decide)

@[opt_monad] theorem ty_width_ne_128_of_not_isInt {t : Ty} (h : ¬t.isInt = true)
    (hv : t.isVec = false) :
    (128 == t.width) = false := by
  cases t <;> simp_all [Ty.width]

@[opt_monad] theorem ty_isFloat_ints : Ty.i8.isFloat = false ∧ Ty.i16.isFloat = false ∧
    Ty.i32.isFloat = false ∧ Ty.i64.isFloat = false ∧ Ty.i128.isFloat = false := by decide

attribute [opt_monad] Bool.false_and Bool.true_and

section
variable {σ : Type} (G : EGraph σ)

@[opt_monad] theorem ctorFn_f32_from_uint_zero (s : St σ) :
    ctorFn G "f32_from_uint" [.int 0] s = .error "unmodeled extern constructor f32_from_uint" :=
  rfl

@[opt_monad] theorem ctorFn_f64_from_uint_zero (s : St σ) :
    ctorFn G "f64_from_uint" [.int 0] s = .error "unmodeled extern constructor f64_from_uint" :=
  rfl

@[opt_monad] theorem ctorFn_f16_zero (s : St σ) :
    ctorFn G "f16_zero" [] s = .error "unmodeled extern constructor f16_zero" :=
  rfl

end

theorem scalar_zero_error_elim {ε α : Type} {e : ε} {a : α} {P : Prop}
    (h : (Except.error e : Except ε α) = .ok a) : P := nomatch h

set_option hygiene false in
macro "rule_scalar_zero_rhs" : tactic => `(tactic| (
  all_goals (
    opt_eval hev [tyInt_ofClif_notInt, tyInt_ofClif_vector, ty_isFloat_vector]
    repeat' (split at hev <;> (try (rename_i hq; opt_split_ite hq <;>
      (try simp only [Option.some.injEq, reduceCtorEq, Bool.false_eq_true, ite_false, ↓reduceIte] at hq) <;>
      try subst hq)) <;> try opt_eval hev [tyInt_ofClif_notInt, tyInt_ofClif_vector, ty_isFloat_vector])
    try (simp only [reduceCtorEq] at hev; done)
    try simp only [Option.map_eq_some_iff, Option.map_eq_none_iff] at *
    opt_destruct
    all_goals subst_vars
    all_goals first
    | exact Opt.Proof.scalar_zero_error_elim hev
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at hev
       obtain ⟨rfl, rfl, rfl⟩ := hev
       simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, V.value.injEq, reduceCtorEq] at hm
       all_goals subst hm
       all_goals opt_types))))

set_option hygiene false in
macro "rule_auto_scalar_zero " r:ident : tactic => `(tactic| (
  rule_intro $r
  rule_no_iflets
  rule_lhs hG
  all_goals opt_split_i128
  all_goals opt_split_int
  rule_scalar_zero_rhs
  all_goals (opt_some_subst; rule_finish_b)))

end Opt.Proof
