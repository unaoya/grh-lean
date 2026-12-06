module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Field
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic bounds and identities for quotients and finite sums

## Relation to the literature

Source: known. The proofs use elementary properties of the natural logarithm and real powers.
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

/-- For a natural base at least two, its integer logarithm is at most twice the natural logarithm. -/
lemma natLog_le_two_mul_log {base : ℕ} (hbase : 2 ≤ base) (H : ℕ) :
    (Nat.log base H : ℝ) ≤ 2 * Real.log H := by
  have hbase_real : (2 : ℝ) ≤ base := by exact_mod_cast hbase
  have h_half : (2 : ℝ)⁻¹ ≤ log base := by
    calc (2 : ℝ)⁻¹ = 1 - 2⁻¹ := by norm_num
      _ ≤ log 2 := one_sub_inv_le_log_of_pos two_pos
      _ ≤ log base := log_le_log two_pos hbase_real
  calc (Nat.log base H : ℝ) ≤ logb base H := natLog_le_logb H base
    _ = log H / log base := by rw [logb]
    _ ≤ log H / 2⁻¹ := div_le_div_of_nonneg_left (log_natCast_nonneg H) (by norm_num) h_half
    _ = 2 * log H := by rw [div_inv_eq_mul, mul_comm]

/-- Bound a product with a squared power and the square of a product of scalars by summing
their logarithmic bounds. -/
lemma natCast_pow_sq_mul_exp_mul_sq_le_exp
    {M N G l e : ℕ} (hM : (1 : ℝ) ≤ M) (hG : 0 < G) (hl : l ≤ e)
    {a b : ℝ} (hN : (N : ℝ) ≤ exp a) :
    ((M : ℝ) ^ l) ^ 2 * (exp b * ((N : ℝ) * (exp b * G)) ^ 2) ≤
      exp (2 * (e * log M) + (b + 2 * (a + (b + log G)))) := by
  have h_denominator : ((M : ℝ) ^ l) ^ 2 ≤ exp (2 * (e * log M)) := by
    grw [hl]
    refine le_exp_of_log_le ?_
    simp (disch := positivity) only [log_pow, Nat.cast_ofNat, le_refl]
  grw [h_denominator, hN]
  refine le_exp_of_log_le ?_
  simp (disch := positivity) only [log_mul, log_pow, log_exp, Nat.cast_ofNat, le_refl]

/-- For prime `p`, `(p : ℝ) ^ (x / log p) = exp x`. -/
lemma prime_rpow_div_log_eq_exp (p : ℕ) (hp : p.Prime) (x : ℝ) :
    (p : ℝ) ^ (x / log p) = exp x := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  rw [rpow_def_of_pos hp_pos, mul_comm (log _), div_mul_cancel₀ _ hlog.ne']

/-- For primes in `U`, `∑ p ∈ U, f p / log p * log p = ∑ p ∈ U, f p`. -/
lemma sum_div_log_mul_log (f : ℕ → ℝ) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    ∑ p ∈ U, f p / log p * log p = ∑ p ∈ U, f p := by
  refine sum_congr rfl fun p hp ↦ ?_
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (hU p hp).one_lt)
  exact div_mul_cancel₀ _ hlog.ne'

end Analysis

end
