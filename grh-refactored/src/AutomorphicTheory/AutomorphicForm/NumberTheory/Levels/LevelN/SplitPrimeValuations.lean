module

public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces

/-!
# Valuations at a split level prime

## Relation to the literature

Source: undetermined.
-/

open NumberFields NumberField

@[expose] public section


namespace CyclotomicTower.Parameters

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] {w : FinPlace (P.E s)}

/-- A split prime has valuation `exp (-1)` at every place above it. -/
lemma valuation_natCast_eq_exp_neg_one_of_modEq_one
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    Valued.v (p : LocField w) = WithZero.exp (-1) := by
  simpa [← v_algebraMap_eq_intValuation] using
    intValuation_natCast_eq_exp_neg_one hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_mod)

/-- An algebraic integer whose product with its conjugate is a split prime
has valuation `exp (-1)` at every place dividing it. -/
lemma intValuation_eq_exp_neg_one_of_mul_star_eq_natCast
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) {a : 𝓞 (P.E s)}
    (h_norm : a * star a = p) (ha_mem : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by
  have hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal := by
    simpa [h_norm] using w.asIdeal.mul_mem_right (star a) ha_mem
  exact intValuation_eq_of_mul_star hp_mod hp_mem (c := 1) (by simpa using h_norm)
    p.coprime_one_right ha_mem

end CyclotomicTower.Parameters

end
