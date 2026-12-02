module

public import New.ThetaLift.AuxiliaryPair

/-!
# Ranks, weights and level for the main summand of a theta lift
-/

@[expose] public section

namespace New.Selmer

/-- Numerical and local hypotheses for the representation attached to a theta lift.

The weights are indexed by the lifts. The two level primes specify which places may ramify;
the chosen places and the character order control the eigenvalues of tame inertia.
-/
structure LiftRepresentationData (E : Type*) [Field E] [CMType E] where
  r : ℕ
  t : ℕ
  m : ℕ
  k : ℕ
  halfGap : ℕ
  weight : ℕ → NumberField.InfinitePlace E → ℕ
  rank_add_one : r + 1 = k + m
  r_pos : 0 < r
  k_pos : 0 < k
  r_odd : Odd r
  t_odd : Odd t
  k_even : Even k
  r_add_six_le_t : r + 6 ≤ t
  k_add_t_add_one_le_halfGap : k + t + 1 ≤ halfGap
  hundred_mul_m_le_k : 100 * m ≤ k
  levelPrime : Fin 2 → ℕ
  levelPrime_prime : ∀ i, (levelPrime i).Prime
  levelPrime_injective : Function.Injective levelPrime
  chosenPlaces : Finset (FinPlace E)
  chosen_conj_disjoint : ∀ w ∈ chosenPlaces, star w ∉ chosenPlaces
  chosen_above_level : ∀ w ∈ chosenPlaces, ∃ i, ↑(levelPrime i) ∈ w.asIdeal
  above_level_chosen_or_conj : ∀ w i, ↑(levelPrime i) ∈ w.asIdeal →
    w ∈ chosenPlaces ∨ star w ∈ chosenPlaces
  norm_eq_levelPrime : ∀ (w : FinPlace E) i, ↑(levelPrime i) ∈ w.asIdeal → w.q = levelPrime i
  chosenRepresentative : Fin 2 → FinPlace E
  chosenRepresentative_mem : ∀ i, chosenRepresentative i ∈ chosenPlaces
  chosenRepresentative_above : ∀ i, ↑(levelPrime i) ∈ (chosenRepresentative i).asIdeal
  tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ
  characterOrder : ℕ
  tamePart_eq_one : ∀ w ∉ chosenPlaces, tamePart w = 1
  orderOf_tamePart : ∀ w ∈ chosenPlaces, orderOf (tamePart w) = characterOrder
  three_dvd_characterOrder : 3 ∣ characterOrder
  characterOrder_sq_dvd : ∀ i, characterOrder ^ 2 ∣ levelPrime i - 1
  rank_is_pow_three : ∃ a : ℕ, r = 3 ^ (a + 1)
  characterOrder_not_dvd : ∀ p : ℕ, p.Prime → ∀ j ∈ Set.Icc 1 m,
    ∀ u ∈ Set.Icc 1 (4 * r + 2), ∀ b : ℕ, ¬characterOrder ∣ j * (p ^ b * u)
  chosenGroupOrder : ℕ
  chosenGroupOrder_pos : 0 < chosenGroupOrder
  levelPrime_pow_sub_one_dvd : ∀ i d, 1 ≤ d → d ≤ r →
    levelPrime i ^ d - 1 ∣ chosenGroupOrder

/-- The separation between consecutive lift weights. -/
def LiftRepresentationData.gap {E : Type*} [Field E] [CMType E]
    (A : LiftRepresentationData E) : ℕ :=
  2 * A.halfGap

end New.Selmer
