module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Tactic.GRewrite

/-! # Logarithmic sums of valuations and weights -/

@[expose] public section

open Finset Real
open scoped BigOperators

/-- Summed over a finite set `T` of primes `p` with weights `log p`, the `p`-adic valuations of a
natural number `a` are at most `log b` for every natural number `b ≥ a`. -/
lemma New.Selmer.sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ p ∈ T, (padicValNat p a : ℝ) * log p ≤ log b :=
  calc ∑ p ∈ T, (padicValNat p a : ℝ) * log p = ∑ p ∈ T, a.factorization p * log p :=
      sum_congr rfl fun p hp ↦ by rw [a.factorization_def (hT p hp)]
    _ ≤ ∑ p ∈ T ∪ a.factorization.support, a.factorization p * log p := by
      grw [← T.subset_union_left]
    _ = log a := by
      rw [log_nat_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ subset_union_right _ (by simp)]
    _ ≤ log b := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [a.cast_nonneg (α := ℝ)]) (Nat.cast_le.2 hab)

/-- A finite sum of the logarithms weighted by `2⁻ˡ` is bounded by 2. -/
lemma New.Selmer.sum_half_pow_mul_log_le (T : Finset ℕ) :
    ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ 2 :=
  calc ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ ∑ l ∈ T, l * (1 / 2 : ℝ) ^ l :=
      sum_le_sum fun l _ ↦ by grw [log_le_self l.cast_nonneg, mul_comm]
    _ ≤ 1 / 2 / (1 - 1 / 2) ^ 2 :=
      sum_le_hasSum T (by simp) (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := by norm_num

/-- Bounds for two logarithmic sums combine with nonnegative coefficients. -/
lemma New.Selmer.sum_mul_log_le_of_weighted_add (T : Finset ℕ) {f g : ℕ → ℝ}
    {a b c d : ℝ} (ha : ∑ p ∈ T, f p * log p ≤ a) (hb : ∑ p ∈ T, g p * log p ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∑ p ∈ T, (c * f p + d * g p) * log p ≤ c * a + d * b := by
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb hd)
