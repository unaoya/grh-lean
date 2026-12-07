module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Exponential norm bounds with the hook number -/

open SchurModule

@[expose] public section

namespace ThetaLift

/-- The diagram bound for the hook number gives a squared norm bound when
combined with the denominator and the bound for the period. -/
lemma hookNumber_mul_periodBound_sq_le_exp
    {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (rank : Φ → ℕ)
    {N boxBound : ℕ} {sourceLog denominatorLog periodLog productLog : ℝ}
    (h_boxes : (∑ τ : Φ, ∑ h ∈ Finset.range (rank τ), h * κ τ h) ≤ boxBound)
    (h_denominator : (N : ℝ) ≤ Real.exp denominatorLog)
    (h_product : (((boxBound : ℝ) ^ boxBound) ^ 3) *
      Real.exp denominatorLog * Real.exp periodLog ≤ Real.exp productLog) :
    ((hookNumber κ rank : ℝ) * N * (Real.exp periodLog * Real.sqrt (Real.exp sourceLog))) ^ 2 ≤
      Real.exp (2 * productLog + sourceLog) := by
  have h_hook : (0 : ℝ) ≤ hookNumber κ rank := by exact_mod_cast hookNumber_pos.le
  have h_hook_le : (hookNumber κ rank : ℝ) ≤ ((boxBound : ℝ) ^ boxBound) ^ 3 := by
    exact_mod_cast (hookNumber_le h_boxes)
  have h_scale : (hookNumber κ rank : ℝ) * N * Real.exp periodLog ≤ Real.exp productLog :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul h_hook_le h_denominator (Nat.cast_nonneg N) (by positivity))
      (Real.exp_nonneg _)).trans h_product
  calc
    _ ≤ (Real.exp productLog * Real.sqrt (Real.exp sourceLog)) ^ 2 := by
      apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg h_hook (Nat.cast_nonneg N)) (by positivity))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_scale (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (Real.exp_nonneg _), ← Real.exp_nat_mul, Nat.cast_ofNat, Real.exp_add]

end ThetaLift

end
