module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith

/-!
# Dimension and logarithmic costs of a short family

If a family misses at most half the target dimension, it is nonempty and
the dimension ratio is at most two. The cost combines three bounds for short
lengths with the loss when the prime gains are rounded.
-/

@[expose] public section

namespace ProductFormula

open Finset Real

/-- The sum of weights against the logarithms of the indices in `S`. -/
noncomputable def weightedLogSum (S : Finset ℕ) (weight : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, weight p * log p

/-- Expand the logarithmically weighted sum over its index set. -/
lemma weightedLogSum_eq_sum (S : Finset ℕ) (weight : ℕ → ℝ) :
    weightedLogSum S weight = ∑ p ∈ S, weight p * log p :=
  rfl

/-- The three short-length costs and twice the difference of the prime gain sums. -/
noncomputable def shortLengthGainLogCost (shortThreshold liftError classFactor : ℝ)
    (primes : Finset ℕ) (levelPrime : ℕ) (gain : ℕ → ℝ) (roundedGain : ℕ → ℤ) : ℝ :=
  log shortThreshold + liftError + log classFactor +
    2 * (weightedLogSum primes gain - weightedLogSum (primes ∪ {levelPrime}) (fun p ↦ (roundedGain p : ℝ)))

/-- When a family misses at most half of a positive target dimension, its
cardinality is positive and the target-to-family ratio is at most two. -/
theorem card_pos_and_dim_div_card_le_two_of_sub_le_half {dim n : ℕ}
    (h_dim : 0 < dim) (h_few : (dim : ℝ) - n ≤ 2⁻¹ * dim) :
    0 < n ∧ (dim : ℝ) / n ≤ 2 := by
  have h_half : (dim : ℝ) ≤ 2 * n := by linarith only [h_few]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_right ((Nat.cast_pos.2 h_dim).trans_le h_half) zero_le_two
  exact ⟨Nat.cast_pos.1 hn_pos, (div_le_iff₀ hn_pos).2 h_half⟩

/-- The sum `∑_{p ∈ U} (s * loss p - n * gain p) * log p` is at most
`s * B - n * ∑_{p ∈ S} gain p * log p` when the gains vanish on `U ∖ S`
and `B` bounds the sum of the losses weighted by `log p`. -/
theorem sum_scaledLoss_sub_scaledGain_mul_log_le
    {U S : Finset ℕ} (hSU : S ⊆ U) (loss : ℕ → ℝ) (gain : ℕ → ℤ)
    {sourceSize familySize lossBound : ℝ} (h_size : 0 ≤ sourceSize)
    (h_support : ∀ p ∈ U, p ∉ S → gain p = 0)
    (h_loss : ∑ p ∈ U, loss p * log p ≤ lossBound) :
    ∑ p ∈ U, (sourceSize * loss p - familySize * (gain p : ℝ)) * log p ≤
      sourceSize * lossBound - familySize * ∑ p ∈ S, (gain p : ℝ) * log p := by
  have h_gain : ∑ p ∈ U, (gain p : ℝ) * log p = ∑ p ∈ S, (gain p : ℝ) * log p :=
    (sum_subset hSU fun p hp h_out ↦ by rw [h_support p hp h_out, Int.cast_zero, zero_mul]).symm
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, h_gain]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left h_loss h_size) _

end ProductFormula
