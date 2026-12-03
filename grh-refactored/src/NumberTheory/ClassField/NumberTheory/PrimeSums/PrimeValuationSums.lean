module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Tactic.GRewrite

/-! # Logarithmic sums of valuations and weights -/

@[expose] public section

open Finset Real
open scoped BigOperators

/-- A finite sum of the logarithms weighted by `2⁻ˡ` is bounded by 2. -/
lemma ClassField.Selmer.sum_half_pow_mul_log_le (T : Finset ℕ) :
    ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ 2 :=
  calc ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ ∑ l ∈ T, l * (1 / 2 : ℝ) ^ l :=
      sum_le_sum fun l _ ↦ by grw [log_le_self l.cast_nonneg, mul_comm]
    _ ≤ 1 / 2 / (1 - 1 / 2) ^ 2 :=
      sum_le_hasSum T (by simp) (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := by norm_num

/-- Bounds for two logarithmic sums combine with nonnegative coefficients. -/
lemma ClassField.Selmer.sum_mul_log_le_of_weighted_add (T : Finset ℕ) {f g : ℕ → ℝ}
    {a b c d : ℝ} (ha : ∑ p ∈ T, f p * log p ≤ a) (hb : ∑ p ∈ T, g p * log p ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∑ p ∈ T, (c * f p + d * g p) * log p ≤ c * a + d * b := by
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb hd)
