module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import NumberTheory.CyclotomicTower.Setting.Parameters.SplitPrimeProductNorm

/-!
# Norm multiples in the first-factor level modulus

## Relation to the literature

Source: undetermined.
-/

open NumberFields UnitaryGroups

@[expose] public section


namespace AutomorphicForm.LevelPlaces

open NumberField Ideal Finset Fintype

/-- `↑((∏ w ∈ Q, w.q) * (p 0 * p 1) ^ c) ∈ (S.levelModulus c).ideal`, where `S`
combines the places above the split prime factors of `a * star a` with the twist support `Q`. -/
lemma mul_twistNorm_mem_levelModulus_of_splitPrimeProductNorm
    {P : CyclotomicTower.Parameters} {s : ℕ} {a : 𝓞 (P.E s)}
    (p : Fin 2 → ℕ) (h_splitNorm : P.IsSplitPrimeProductNorm s p a)
    (Q : Finset (FinPlace (P.E s)))
    (apart :
      letI : ∀ i, Fact (p i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
      IsConjApart (Sum.elim (FinPlace.ofAbovePrimeDividing a p)
        (Subtype.val : ↥Q → FinPlace (P.E s)))) (c : ℕ) :
    letI : ∀ i, Fact (p i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
    (↑((∏ w ∈ Q, w.q) * (p 0 * p 1) ^ c) : 𝓞 (P.E s)) ∈
      ((ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing a p) Q apart).levelModulus c).ideal := by
  let : ∀ i, Fact (p i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
  let w := FinPlace.ofAbovePrimeDividing a p
  have h_norm : a * star a = (p 0 * p 1 : ℕ) := by
    simpa only [Fin.prod_univ_two] using h_splitNorm.mul_star
  let : NeZero (p 0 * p 1) := ⟨Nat.mul_ne_zero (h_splitNorm.prime 0).ne_zero
    (h_splitNorm.prime 1).ne_zero⟩
  have ha := NumberFields.ne_zero_of_mul_star_eq_natCast h_norm
  have h_factors := NumberFields.mul_star_eq_prime_mul_coprime h_norm h_splitNorm.prime h_splitNorm.injective
  have h_distinct := CyclotomicTower.Parameters.isConjApart_ofAbovePrimeDividing
    h_splitNorm.modEq_one h_factors h_splitNorm.injective
  have hM : (↑(p 0 * p 1) : 𝓞 (P.E s)) ∈ ∏ i, (w i).asIdeal := by
    rw [← NumberFields.span_singleton_eq_prod_asIdeal w ha
      (FinPlace.range_ofAbovePrimeDividing h_norm) h_distinct.injective
      (fun hv ↦ CyclotomicTower.Parameters.intValuation_eq_exp_neg_one_of_mem
        h_splitNorm.modEq_one h_factors hv),
      mem_span_singleton]
    exact Dvd.intro _ h_norm
  rw [← Q.prod_coe_sort FinPlace.q]
  simp only [levelModulus, ofFamilyAndFinset, ite_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  rw [Nat.cast_mul] at hM
  exact mul_mem_mul_rev (Ideal.pow_mem_pow hM c) (prod_mem_prod fun u _ ↦ absNorm_mem u.1.asIdeal)

end AutomorphicForm.LevelPlaces
