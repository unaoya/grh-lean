module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic bounds for quotients and finite sums

## Relation to the literature

Source: known. The proofs use elementary upper and lower bounds for the natural logarithm.
-/

@[expose] public section

namespace Analysis

open Finset Real

/-- A positive power of a natural number at least two exceeds one. -/
lemma natCast_pow_sub_one_pos_of_two_le {N k : ℕ} (hN : 2 ≤ N) (hk : 0 < k) :
    (0 : ℝ) < (N : ℝ) ^ k - 1 := by
  have hN_one : 1 < N := hN
  exact sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hN_one) hk.ne')

/-- For `N ≥ 2` and positive `k`, the logarithm of `N ^ k / (N ^ k - 1)` is at most `2 / N`. -/
lemma log_natCast_pow_div_pow_sub_one_le {N k : ℕ} (hN : 2 ≤ N) (hk : 0 < k) :
    log ((N : ℝ) ^ k / (N ^ k - 1)) ≤ 2 / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
  have hN_two : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_pow : (N : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast Nat.le_self_pow hk.ne' N
  have h_den := natCast_pow_sub_one_pos_of_two_le hN hk
  calc _ ≤ (N : ℝ) ^ k / (N ^ k - 1) - 1 := log_le_sub_one_of_pos (by positivity)
    _ = 1 / (N ^ k - 1) := by field
    _ ≤ 2 / N := by
      field_simp
      linarith

/-- Bound a constant sum on a natural interval by the logarithmic lower estimate at `1 + x`. -/
lemma sum_Ico_const_le_log_one_add_sub {k r : ℕ} (hkr : k ≤ r) {x err c : ℝ}
    (hx : 0 ≤ x) (h : ((r : ℝ) - k) * err + c ≤ 2 * x / (x + 2)) :
    ∑ _i ∈ Ico k r, err ≤ log (1 + x) - c := by
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkr]
  linarith [le_log_one_add_of_nonneg hx]

/-- For real numbers at least two, division by one of them removes at least one from the other. -/
lemma div_le_sub_one_of_two_le {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    x / y ≤ x - 1 := by
  calc
    x / y ≤ x / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hy
    _ ≤ x - 1 := by linarith

end Analysis

end
