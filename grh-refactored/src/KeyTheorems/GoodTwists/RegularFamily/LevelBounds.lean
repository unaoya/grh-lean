module

public import KeyTheorems.GoodTwists.RegularFamily.RepresentationData
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs

/-!
# Level and rank bounds for regular twists

A split generator supplies the projection and main-summand level conditions.
The rank bounds compare the size of a lift with the upper critical point.
-/

open AutomorphicForm ClassField CyclotomicTower NumberFields

@[expose] public section


open Rows

namespace GoodTwists.Selmer


/-- The split level of the projection operators has a common inertia order for
both ranks, trivial tame characters off the chosen places and at most
`4 * Core.numInfPlaces F` places over the level primes. -/
structure LiftLevel.HasProjectionLevel {F : Type} [Field F] [CMType F]
    (level : LiftLevel F) (ranks : LiftRankBounds)
    (ω : (w : FinPlace F) → MulChar (ResField w) ℂ) (groupOrder : ℕ) : Prop where
  isSplit : level.IsSplit
  isCommonInertiaOrder : level.IsCommonInertiaOrder (max ranks.r (ranks.t - 1)) groupOrder
  tamePart_eq_one_off : ∀ w ∉ level.chosenPlaces, ω w = 1
  card_placesAboveLevel_le : ∀ T : Finset (FinPlace F), (T : Set (FinPlace F)) ⊆ level.placesAboveLevel →
    T.card ≤ 4 * Core.numInfPlaces F

/-- The split level, tame characters and common inertia order used to attach
a main summand. The tame characters are trivial off the chosen places. -/
structure LiftLevel.HasMainSummandLevel {E : Type} [Field E] [CMType E]
    (level : LiftLevel E) (ranks : LiftRankBounds)
    (ω : (w : FinPlace E) → MulChar (ResField w) ℂ) (order groupOrder : ℕ) : Prop where
  isSplit : level.IsSplit
  hasTameOrder : HasLiftTameOrder level ω order
  isCommonInertiaOrder : level.IsCommonInertiaOrder ranks.r groupOrder
  tamePart_eq_one_off : ∀ w ∉ level.chosenPlaces, ω w = 1

/-- A split generator and the order of its residue linear groups give the
level hypotheses for the projection bound. -/
theorem liftLevel_hasProjectionLevel_of_generator
    {P : Parameters} {s : ℕ} {a : NumberField.RingOfIntegers (P.E s)} {q : Fin 2 → ℕ}
    {ranks : LiftRankBounds} {ambientRank : ℕ}
    {ω : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (h_splitNorm : P.IsSplitPrimeProductNorm s q a)
    (h_rank : max ranks.r (ranks.t - 1) ≤ ambientRank)
    (h_off : ∀ w, a ∉ w.asIdeal → ω w = 1) :
    (⟨q, {w | a ∈ w.asIdeal}⟩ : LiftLevel (P.E s)).HasProjectionLevel ranks ω
      (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) ambientRank) := by
  let _ (i : Fin 2) : Fact (q i).Prime := ⟨h_splitNorm.prime i⟩
  have h_factors := h_splitNorm.mul_star_eq_prime_mul_coprime
  exact ⟨liftLevel_isSplit_of_generator h_splitNorm.modEq_one h_factors h_splitNorm.injective,
    liftLevel_commonInertiaOrder_of_generator h_splitNorm.modEq_one h_factors h_rank, h_off,
    fun T hT ↦ card_le_of_subset_placesAbovePrimes h_splitNorm.modEq_one h_factors (T := T) hT⟩

/-- A projection level also serves as a main-summand level when the residue
character has the required tame order. -/
theorem LiftLevel.HasProjectionLevel.hasMainSummandLevel
    {F : Type} [Field F] [CMType F] {level : LiftLevel F} {ranks : LiftRankBounds}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ} {order groupOrder : ℕ}
    (h : level.HasProjectionLevel ranks ω groupOrder) (h_order : HasLiftTameOrder level ω order) :
    level.HasMainSummandLevel ranks ω order groupOrder :=
  ⟨h.isSplit, h_order, h.isCommonInertiaOrder.of_le (le_max_left _ _), h.tamePart_eq_one_off⟩

/-- A split generator and a residue character of order `P.q₂ stage` give the
level conditions for both the projection bounds and the main summands. -/
theorem liftLevel_hasProjectionAndMainSummandLevels_of_generator
    {P : Parameters} {stage : ℕ} {a : NumberField.RingOfIntegers (P.E stage)}
    {q : Fin 2 → ℕ} {ranks : LiftRankBounds} {ambientRank : ℕ}
    {ω : (w : FinPlace (P.E stage)) → MulChar (ResField w) ℂ}
    (h_split : P.IsSplitPrimeProductNorm stage q a)
    (h_rank : max ranks.r (ranks.t - 1) ≤ ambientRank)
    (h_off : ∀ w, a ∉ w.asIdeal → ω w = 1)
    (h_order : ∀ w, a ∈ w.asIdeal → orderOf (ω w) = P.q₂ stage)
    (h_dvd : ∀ i, (P.q₂ stage) ^ 2 ∣ q i - 1) :
    let level : LiftLevel (P.E stage) := ⟨q, {w | a ∈ w.asIdeal}⟩
    let groupOrder := residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) ambientRank
    level.HasProjectionLevel ranks ω groupOrder ∧
      level.HasMainSummandLevel ranks ω (P.q₂ stage) groupOrder := by
  have h_projection := liftLevel_hasProjectionLevel_of_generator h_split h_rank h_off
  exact ⟨h_projection, h_projection.hasMainSummandLevel
    (hasLiftTameOrder_of_orderOf_eq h_order h_dvd)⟩

end GoodTwists.Selmer

/-- A bound on the square of twice an upper rank also bounds each smaller rank. -/
lemma Nat.two_mul_sq_lt_of_le {rank upper p : ℕ} (h_rank : rank ≤ upper)
    (h_bound : (2 * upper) ^ 2 < p) : (2 * rank) ^ 2 < p :=
  (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank) 2).trans_lt h_bound

namespace ClassField.CriticalPair

open NumberField LevelPlaces

/-- If the critical points are at most `rank`, their lift ranks are at most `2 * rank`. -/
lemma HasLiftRank.card_le_twice_of_pointUpper_le
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper rank : ℕ} {weightUpper : ℝ} {n : Type} [Fintype n]
    {p : CriticalPair E allowed pointUpper weightUpper} (h : p.HasLiftRank n)
    (h_rank : pointUpper ≤ rank) : Fintype.card n ≤ 2 * rank :=
  h.1.le.trans (Nat.mul_le_mul_left 2 (p.z_mem.2.trans h_rank))

end ClassField.CriticalPair
