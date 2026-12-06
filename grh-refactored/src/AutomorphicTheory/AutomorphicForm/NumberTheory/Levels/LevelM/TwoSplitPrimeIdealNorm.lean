module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders

/-!
# The ideal norm of a generator with two split-prime factors

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower NumberFields

@[expose] public section


open Ideal in
/-- The principal ideal of a generator with norm a product of two distinct split primes
has absolute norm equal to their product raised to the number of infinite places. -/
lemma absNorm_span_singleton_eq_primeProd_pow
    {P : Parameters} {s : ℕ} {a : NumberField.RingOfIntegers (P.E s)} {p : Fin 2 → ℕ}
    [∀ i, Fact (p i).Prime] (ha : a ≠ 0)
    (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : ∀ i, a * star a = p i * p i.rev ∧ (p i).Coprime (p i.rev))
    (h_injective : Function.Injective p) :
    absNorm (span {a}) = (p 0 * p 1) ^ Core.numInfPlaces (P.E s) := by
  have h_rev : (0 : Fin 2).rev = 1 := by decide
  have h_prod : a * star a = (p 0 * p 1 : ℕ) := by
    simpa only [Nat.cast_mul, h_rev] using (h_norm (0 : Fin 2)).1
  rw [NumberFields.absNorm_span_singleton_eq_prod_q (FinPlace.ofAbovePrimeDividing a p) ha
    (FinPlace.range_ofAbovePrimeDividing h_prod)
    (Parameters.isConjApart_ofAbovePrimeDividing h_split h_norm h_injective).injective
    (Parameters.intValuation_eq_exp_neg_one_of_mem h_split h_norm),
    Parameters.prod_q_ofAbovePrimeDividing h_split h_norm]
