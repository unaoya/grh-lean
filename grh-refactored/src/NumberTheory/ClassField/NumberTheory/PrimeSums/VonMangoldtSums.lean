module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounds for partial sums of the von Mangoldt function

Chebyshev's bound controls the cumulative sum. The weighted sum with weights
`1 / n` is bounded by the logarithm using the convolution formula for `log`.
-/

@[expose] public section

namespace ClassField

open ArithmeticFunction Finset Nat Real

/-- Chebyshev's bound with a round constant: `∑_{n ≤ z} Λ(n) ≤ 6 z` for `z ≥ 0`. -/
lemma sum_Icc_vonMangoldt_le_six_mul {z : ℝ} (hz : 0 ≤ z) : ∑ n ∈ Icc 0 ⌊z⌋₊, vonMangoldt n ≤ 6 * z :=
  calc ∑ n ∈ Icc 0 ⌊z⌋₊, vonMangoldt n = Chebyshev.psi z := (Chebyshev.psi_eq_sum_Icc z).symm
    _ ≤ (Real.log 4 + 4) * z := Chebyshev.psi_le_const_mul_self hz
    _ ≤ 6 * z := by gcongr; linarith [log_four_eq, log_two_lt_d9]

/-- A bound of Mertens's type: `∑_{n ≤ N} Λ(n) / n ≤ 2 log N`. -/
lemma sum_vonMangoldt_div_le (N : ℕ) : ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  -- Use `N / n ≤ 2 ⌊N / n⌋` for `n ≤ N` and `∑ Λ(n) ⌊N / n⌋ = log N! ≤ N log N`.
  obtain rfl | hN := N.eq_zero_or_pos
  · simp
  have h_floor (n : ℕ) (hn : n ∈ Ioc 0 N) : (N : ℝ) / n ≤ 2 * (N / n : ℕ) := by
    obtain ⟨hn_pos, hn_le⟩ := mem_Ioc.1 hn
    have h_one : (1 : ℝ) ≤ (N / n : ℕ) := mod_cast Nat.div_pos hn_le hn_pos
    have h_lt : (N : ℝ) / n < (N / n : ℕ) + 1 := by
      simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / n)
    linarith
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hN)
  calc (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n
      ≤ ∑ n ∈ Ioc 0 N, vonMangoldt n * (2 * (N / n : ℕ)) := by
        simp only [mul_sum, mul_div_left_comm (N : ℝ)]
        exact sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (h_floor n hn) vonMangoldt_nonneg
    _ = 2 * ∑ n ∈ Ioc 0 N, Real.log n := by
        simp only [mul_left_comm _ (2 : ℝ), ← mul_sum, ← sum_Ioc_mul_zeta_eq_sum,
          vonMangoldt_mul_zeta, log_apply]
    _ ≤ 2 * ∑ _n ∈ Ioc 0 N, Real.log N := by gcongr with n hn <;> simp_all [mem_Ioc]
    _ = N * (2 * Real.log N) := by simp [mul_left_comm]

end ClassField
