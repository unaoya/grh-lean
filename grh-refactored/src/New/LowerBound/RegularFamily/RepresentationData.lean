module

public import New.LowerBound.RegularFamily.LevelGroupOrders
public import KeyTheorems.GoodTwists.LiftRepresentations.LevelAndWeights
public import KeyTheorems.GoodTwists.LiftRepresentations.AttachedRepresentations

/-!
# Representation hypotheses for the admissible data
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

namespace GoodTwists.Selmer

open CyclotomicTower.Parameters NumberField

/-- `level.IsCommonInertiaOrder rank groupOrder` holds for every
`rank ≤ maxRank` if it holds at `maxRank`. -/
lemma LiftLevel.IsCommonInertiaOrder.of_le {E : Type} [Field E] [NumberField E]
    {level : LiftLevel E} {rank maxRank groupOrder : ℕ}
    (h : level.IsCommonInertiaOrder maxRank groupOrder) (h_rank : rank ≤ maxRank) :
    level.IsCommonInertiaOrder rank groupOrder where
  pos := h.pos
  pow_sub_one_dvd i d hd hd_le := h.pow_sub_one_dvd i d hd (hd_le.trans h_rank)

/-- A short positive exponent times a power of the coefficient prime cannot be
divisible by the tame order. Formerly `New.Selmer.not_q₂_dvd_mul_pow_mul`. -/
lemma not_q₂_dvd_mul_pow_mul {P : Parameters} {stage p maxRank liftCount j t : ℕ} [ThePrime p]
    (h_size : liftCount * (4 * maxRank + 2) < 2 ^ stage)
    (hj : j ∈ Set.Icc 1 liftCount) (ht : t ∈ Set.Icc 1 (4 * maxRank + 2)) (b : ℕ) :
    ¬P.q₂ stage ∣ j * (p ^ b * t) := by
  intro h_dvd
  -- One of the primes `2` and `5` differs from `p`, and both divide `q₀`.
  obtain ⟨q, hqp, hq_prime, hq_dvd⟩ : ∃ q : ℕ, q ≠ p ∧ q.Prime ∧ q ∣ P.q₀ := by
    by_cases h_two : 2 = p
    · exact ⟨5, by omega, Nat.prime_five, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
    · exact ⟨2, h_two, Nat.prime_two, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
  have h_lt : j * t < q ^ stage :=
    calc j * t ≤ liftCount * (4 * maxRank + 2) := Nat.mul_le_mul hj.2 ht.2
      _ < 2 ^ stage := h_size
      _ ≤ q ^ stage := Nat.pow_le_pow_left hq_prime.two_le _
  have h_pow_dvd : q ^ stage ∣ p ^ b * (j * t) :=
    calc q ^ stage ∣ P.q₂ stage := by
          grw [hq_dvd.mul_right P.d, Parameters.q₂, ← le_self_add]
      _ ∣ j * (p ^ b * t) := h_dvd
      _ = p ^ b * (j * t) := mul_left_comm _ _ _
  exact Nat.not_dvd_of_pos_of_lt (mul_pos hj.1 ht.1) h_lt
    ((Nat.coprime_pow_primes stage b hq_prime Fact.out hqp).dvd_mul_left.1 h_pow_dvd)

/-- The size bound gives avoidance of all the short tame powers at once.
Formerly `New.Data.avoidsShortTamePowers`. -/
lemma avoidsShortTamePowers_of_mul_lt {P : Parameters} {stage p maxRank liftCount : ℕ} [ThePrime p]
    (h_size : liftCount * (4 * maxRank + 2) < 2 ^ stage) :
    AvoidsShortTamePowers (P.q₂ stage) p maxRank liftCount :=
  fun _ hj _ ht b ↦ not_q₂_dvd_mul_pow_mul h_size hj ht b

/-- The tame character has the required order for the given level.
Formerly `New.Data.hasLiftTameOrder`. -/
lemma hasLiftTameOrder_of_orderOf_eq {E : Type} [Field E] [NumberField E]
    {P : Parameters} {stage : ℕ} {level : LiftLevel E}
    {χ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_order : ∀ w ∈ level.chosenPlaces, orderOf (χ w) = P.q₂ stage)
    (h_dvd : ∀ i, (P.q₂ stage) ^ 2 ∣ level.levelPrime i - 1) :
    HasLiftTameOrder level χ (P.q₂ stage) where
  orderOf_at_chosen := h_order
  three_dvd := dvd_pow ((Nat.dvd_trans (by norm_num) P.dvd_q₀).mul_right P.d) (by omega)
  sq_dvd_levelPrime := h_dvd

section SplitGenerator

variable {P : Parameters} {stage : ℕ} {a : 𝓞 (P.E stage)} {q : Fin 2 → ℕ}
  [∀ i, Fact (q i).Prime]
  (h_split : ∀ i, q i ≡ 1 [MOD P.q₁ stage * P.d])
  (h_norm : ∀ i, a * star a = q i * q i.rev ∧ (q i).Coprime (q i.rev))

include h_split h_norm in
/-- The prime divisors of the generator define a split level.
Formerly `New.Data.liftLevel_isSplit`. -/
lemma liftLevel_isSplit_of_generator (h_injective : Function.Injective q) :
    (⟨q, {w | a ∈ w.asIdeal}⟩ : LiftLevel (P.E stage)).IsSplit where
  levelPrime_prime i := Fact.out
  levelPrime_injective := h_injective
  chosen_conj_disjoint _ hw := not_mem_star_of_mem h_split h_norm hw
  chosen_above_level := by
    intro w hw
    have h_product : a * star a = (q 0 * q 1 : ℕ) := by
      have h_rev : (0 : Fin 2).rev = 1 := by decide
      simpa only [Nat.cast_mul, h_rev] using (h_norm (0 : Fin 2)).1
    have h_range : w ∈ Set.range (FinPlace.ofAbovePrimeDividing a q) := by
      rw [FinPlace.range_ofAbovePrimeDividing h_product]
      exact hw
    obtain ⟨⟨i, _, _, hi⟩, rfl⟩ := h_range
    exact ⟨i, hi⟩
  above_level_chosen_or_conj _ _ hi :=
    or_iff_not_imp_left.2 (divides_star_iff_ofAbovePrimeDividing h_split h_norm hi).2
  norm_eq_levelPrime _ i := q_eq_of_modEq_one (h_split i)

include h_split h_norm in
/-- The product of residue group orders is a common inertia order up to the
allowed rank. Formerly `New.Data.liftLevel_commonInertiaOrder`. -/
lemma liftLevel_commonInertiaOrder_of_generator {maxRank rank : ℕ} (h_rank : maxRank ≤ rank) :
    (⟨q, {w | a ∈ w.asIdeal}⟩ : LiftLevel (P.E stage)).IsCommonInertiaOrder maxRank
      (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank) where
  pos := NeZero.pos _
  pow_sub_one_dvd _ _ hd hd_le :=
    levelPrime_pow_sub_one_dvd_residueLinearGroupOrder h_split h_norm ⟨hd, hd_le.trans h_rank⟩

end SplitGenerator

end GoodTwists.Selmer
