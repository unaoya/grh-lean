module

public import New.UpperBound.Divisibility.PrimeLossTotals
import Foundations.Analysis.General.Analysis.WeightedFloor

/-!
# Support and rounding of the integral gains

The integer gain `g_p = ⌊gain p - allowedLoss p⌋` can be nonzero at the small nonsplit primes
and the level prime. The logarithmically weighted sum of `gain p - g_p` is at most
`errorUnit + b`. At the level prime `N`, the unrounded gain vanishes, so the difference
there accounts for the level loss and rounding.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace Analysis

open Finset

/-- The weighted floor error has the same bound when the unrounded gains
are summed only on their support inside the set used for rounding. -/
lemma sum_mul_sub_sum_floor_sub_mul_le_of_support
    {α : Type*} {S T : Finset α} (hST : S ⊆ T) (gain loss weight : α → ℝ)
    (h_gain : ∀ q ∈ T, q ∉ S → gain q = 0) (h_weight : ∀ q ∈ T, 0 ≤ weight q) :
    (∑ q ∈ S, gain q * weight q) - (∑ q ∈ T, (⌊gain q - loss q⌋ : ℝ) * weight q) ≤
      (∑ q ∈ T, loss q * weight q) + ∑ q ∈ T, weight q := by
  have h_sum : (∑ q ∈ S, gain q * weight q) = ∑ q ∈ T, gain q * weight q :=
    sum_subset hST fun q hq hqS ↦ by rw [h_gain q hq hqS, zero_mul]
  rw [h_sum]
  exact sum_mul_sub_sum_floor_sub_mul_le T gain loss weight h_weight

end Analysis

namespace ThetaFunction

open Finset

/-- Outside the small nonsplit primes and the level prime, both terms in the
rounded local gain vanish. -/
lemma floor_gainAtPrime_sub_primeLossByKind_eq_zero_of_notMem
    {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d p m k a level : ℕ) [Fact d.Prime] [hp : Fact p.Prime] {cutoff : ℝ}
    (places : Finset Φ) (partner : ℕ → Φ) (weight : Φ → ℕ)
    (h_cutoff : 1 ≤ cutoff)
    (h_lower : ∀ τ, (a : ℝ) / cutoff ≤ weight τ) (h_upper : ∀ τ, (weight τ : ℝ) ≤ a)
    (exceptional : ℕ → Prop) (ordinaryLoss : ℕ → ℝ)
    (exceptionalLoss : ∀ q, q ∈ (range ⌈cutoff⌉₊).filter (fun r : ℕ ↦ Nat.Prime r ∧ chiK d r ≠ 1) → ℝ)
    (levelLoss : ℝ)
    (h_outside : p ∉ (range ⌈cutoff⌉₊).filter (fun q : ℕ ↦ Nat.Prime q ∧ chiK d q ≠ 1) ∪ {level}) :
    ⌊gainAtPrime d p m k a places partner weight -
      New.primeLossByKind ((range ⌈cutoff⌉₊).filter (fun q : ℕ ↦ Nat.Prime q ∧ chiK d q ≠ 1))
        exceptional level ordinaryLoss exceptionalLoss levelLoss p⌋ = 0 := by
  obtain ⟨h_small, h_level⟩ := notMem_union.mp h_outside
  have h_split_or_large : chiK d p = 1 ∨ cutoff ≤ p := by
    simpa only [not_ne_iff] using (Nat.notMem_filter_prime_range_ceil_iff hp.out).1 h_small
  have h_gain := gainAtPrime_eq_zero_of_split_or_cutoff d p m k places partner weight
    h_cutoff h_lower h_upper h_split_or_large
  have h_ne : p ≠ level := by simpa using h_level
  simp [h_gain, New.primeLossByKind, h_small, h_ne]

end ThetaFunction

/-! ## Standard data -/

namespace New.Data

open Real Finset

variable {P : Parameters} (D : Data P)

/-- The integer gain exponent is zero outside the small nonsplit primes and the level prime. -/
lemma gainExponent_eq_zero_of_notMem (p : ℕ) [Fact p.Prime]
    (hp : p ∉ D.smallNonsplitPrimes ∪ {D.N}) : D.gainExponent p = 0 := by
  exact ThetaFunction.floor_gainAtPrime_sub_primeLossByKind_eq_zero_of_notMem
    P.d p D.m D.k D.a D.N (cutoff := D.x₁) D.aPlaces (fun e ↦ D.placeOfInt (-p ^ e)) D.weight
    D.le_of_hasLogBound (fun τ ↦ (D.weight_mem_Icc τ).1) (fun _ ↦ D.le_of_hasLogBound)
    D.IsExceptional _ _ _ hp

/-- Weight the unrounded gains and integer gain exponents by `log p`. The difference
of the two sums is at most `D.errorUnit + D.b`. The integer sum includes the level prime,
where the unrounded gain is zero. -/
lemma sum_gain_mul_log_sub_sum_gainExponent_mul_log_le :
    (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) -
      (∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gainExponent p : ℝ) * log p) ≤
    D.errorUnit + D.b := by
  refine (Analysis.sum_mul_sub_sum_floor_sub_mul_le_of_support subset_union_left
    D.gain D.allowedLoss (fun p : ℕ ↦ log p) ?_
    (fun p hp ↦ log_nonneg (Nat.one_le_cast.2 (Nat.prime_of_mem_filter_prime_union_singleton D.N_prime hp).one_le))).trans ?_
  · intro p hp hp_notMem
    rw [mem_singleton.1 ((mem_union.1 hp).resolve_left hp_notMem)]
    exact ThetaFunction.gainAtPrime_eq_zero_of_split P.d D.N D.m D.k D.a D.aPlaces
      (fun e ↦ D.placeOfInt (-D.N ^ e)) D.weight
      (Parameters.chiK_eq_one_of_modEq_one
        (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq))
  · exact add_le_add (D.sum_allowedLoss_mul_log_le _) D.sum_log_smallNonsplitPrimes_union_le

end New.Data

end
