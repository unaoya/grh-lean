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

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

variable {p : ℕ} [ThePrime p] {P : Parameters} {D : Data P}

/-- Let `D` be the data of the construction with parameters `P`, so that `D.m` is the number of
lifts and `D.r` the rank of the target, and let `1 ≤ j ≤ D.m`, `1 ≤ t ≤ 4 * D.r + 2`. Let
`s = D.towerExp`
be the exponent with `2 ^ s = D.m ^ 22`. The number `P.q₂ s` is a multiple of `P.q₀ ^ s` and is the
order of the fixed residue field characters `D.chiMLocal` at the chosen places of `D.E` above the
level. It does not divide `j * t` times a power of `p`. -/
lemma not_q₂_dvd_mul_pow_mul {j t : ℕ} (hj : j ∈ Set.Icc 1 D.m)
    (ht : t ∈ Set.Icc 1 (4 * D.r + 2)) (b : ℕ) : ¬P.q₂ D.towerExp ∣ j * (p ^ b * t) := by
  -- For a prime `q ≠ p` dividing `q₀` we would get `q ^ D.towerExp ∣ j * t`, but
  -- `0 < j * t < q ^ D.towerExp`.
  intro h_dvd
  -- one of the primes `2` and `5`, which divide `1680` and hence `q₀`
  obtain ⟨q, hpℓ, hp_prime, hp_dvd⟩ : ∃ q : ℕ, q ≠ p ∧ q.Prime ∧ q ∣ P.q₀ := by
    by_cases h_two : 2 = p
    · exact ⟨5, by omega, Nat.prime_five, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
    · exact ⟨2, h_two, Nat.prime_two, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
  have h_lt : j * t < q ^ D.towerExp :=
    calc j * t ≤ D.m * (4 * D.r + 2) := Nat.mul_le_mul hj.2 ht.2
      _ < 2 ^ D.towerExp := D.nat_lt_of_hasLogBound
      _ ≤ q ^ D.towerExp := Nat.pow_le_pow_left hp_prime.two_le _
  have h_pow_dvd : q ^ D.towerExp ∣ p ^ b * (j * t) :=
    calc q ^ D.towerExp ∣ P.q₂ D.towerExp := by
          grw [hp_dvd.mul_right P.d, Parameters.q₂, ← le_self_add]
      _ ∣ j * (p ^ b * t) := h_dvd
      _ = p ^ b * (j * t) := mul_left_comm _ _ _
  exact Nat.not_dvd_of_pos_of_lt (mul_pos hj.1 ht.1) h_lt
    ((Nat.coprime_pow_primes D.towerExp b hp_prime Fact.out hpℓ).dvd_mul_left.1 h_pow_dvd)

end New.Selmer

namespace New.Data

open Selmer

variable {P : Parameters} (D : Data P)

/-- The ranks and number of lifts used in the bounds for the standard family. -/
def liftRankBounds : LiftRankBounds :=
  ⟨D.r, D.t, D.m, D.k⟩

lemma liftRank_pow_three : ∃ a : ℕ, D.liftRankBounds.r = 3 ^ (a + 1) :=
  ⟨rankPowerIndex 3 D.r, D.ternaryPowerIndex_spec⟩

/-- The high weights and half their separation in the standard family. -/
noncomputable def liftWeightSchedule : LiftWeightSchedule D.E :=
  ⟨D.halfGap, D.liftWeight⟩

/-- The principal level and the selected half of its places in the standard family. -/
noncomputable def liftLevel : LiftLevel D.E :=
  ⟨D.levelPrime, {w | D.IsChosen w}⟩

lemma liftLevel_isSplit : D.liftLevel.IsSplit where
  levelPrime_prime := D.levelPrime_prime
  levelPrime_injective := D.levelPrime_injective
  chosen_conj_disjoint _ hw := (hw : D.IsChosen _).not_star
  chosen_above_level _ hw := (hw : D.IsChosen _).mem_placesAboveM
  above_level_chosen_or_conj _ _ hi :=
    or_iff_not_imp_left.2 ((D.isChosen_star_iff hi).2)
  norm_eq_levelPrime _ _ := D.q_eq_levelPrime

lemma hasLiftTameOrder : HasLiftTameOrder D.liftLevel D.chiMLocal (P.q₂ D.towerExp) where
  orderOf_at_chosen _ hw := D.orderOf_chiMLocal hw
  three_dvd := dvd_pow ((Nat.dvd_trans (by norm_num) P.dvd_q₀).mul_right P.d) (by omega)
  sq_dvd_levelPrime := D.dvd_levelPrime_sub_one

lemma liftLevel_commonInertiaOrder :
    D.liftLevel.IsCommonInertiaOrder D.liftRankBounds.r D.chosenGroupOrder where
  pos := Nat.pos_of_ne_zero (NeZero.ne _)
  pow_sub_one_dvd _ _ hd hd_le :=
    levelPrime_pow_sub_one_dvd_chosenGroupOrder D
      ⟨hd, hd_le.trans (D.nat_le_of_hasLogBound : D.r ≤ D.r * D.t)⟩

lemma avoidsShortTamePowers (p : ℕ) [ThePrime p] :
    AvoidsShortTamePowers (P.q₂ D.towerExp) p D.liftRankBounds.r D.liftRankBounds.m :=
  fun _ hj _ hu b ↦ not_q₂_dvd_mul_pow_mul (D := D) hj hu b

end New.Data
