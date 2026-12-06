module

public import NumberTheory.NumberFields.Adelic.Adeles.Modulus

/-!
# Valuation of a quotient of modulus generators

Dividing the generator of `I * ∏_{w ∈ S} w` by an idele with the valuations of `I` gives valuation
`exp (-1)` on `S` and `1` elsewhere.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


namespace AutomorphicForm
end AutomorphicForm
namespace NumberFields.Modulus
open AutomorphicForm

open Finset NumberField UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

open scoped Classical in
/-- If `𝔪 = I * ∏_{v ∈ S} v`, then the order of `𝔪.generator / a` at `w` is one on `S` and zero
elsewhere, provided that the order of `a` at `w` equals the multiplicity of `w` in `I`. -/
lemma valued_generator_div_of_ideal_eq_mul_prod (𝔪 : Modulus E) {I : Ideal (𝓞 E)}
    {S : Finset (FinPlace E)} (h_ideal : 𝔪.ideal = I * ∏ v ∈ S, v.asIdeal)
    {a : (𝔸f E)ˣ} (w : FinPlace E)
    (h_a : Valued.v (a.val w) = WithZero.exp (-(multiplicity w.asIdeal I : ℤ))) :
    Valued.v ((𝔪.generator / a).val w) = if w ∈ S then WithZero.exp (-1) else 1 := by
  have h_prod : multiplicity w.asIdeal (∏ v ∈ S, v.asIdeal) = if w ∈ S then 1 else 0 := by
    rw [← count_normalizedFactors_eq_multiplicity
      (Finset.prod_ne_zero_iff.2 fun v _ ↦ v.prime.ne_zero), Finset.prod,
      normalizedFactors_prod_of_prime (by simp [prime])]
    simp [count_map_eq_count', asIdeal_injective, count_eq_of_nodup S.nodup]
  have h_ne : I * (∏ v ∈ S, v.asIdeal) ≠ ⊥ := h_ideal ▸ 𝔪.ne_bot
  have h_mult : multiplicity w.asIdeal 𝔪.ideal =
      multiplicity w.asIdeal I + if w ∈ S then 1 else 0 := by
    rw [h_ideal, multiplicity_mul w.prime (.of_prime_left w.prime h_ne), h_prod]
  have h_mul : (𝔪.generator / a).val * a.val = 𝔪.generator.val := by
    rw [← Units.val_mul, div_mul_cancel]
  have h_val : Valued.v ((𝔪.generator / a).val w) * Valued.v (a.val w) =
      Valued.v (𝔪.generator.val w) := by
    rw [← h_mul, ← map_mul]
    rfl
  rw [h_a, valued_generator, h_mult, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_comm, mul_right_inj' WithZero.exp_ne_zero] at h_val
  split_ifs at h_val ⊢ with hw <;> simp [h_val]

end NumberFields.Modulus
namespace AutomorphicForm
end AutomorphicForm
