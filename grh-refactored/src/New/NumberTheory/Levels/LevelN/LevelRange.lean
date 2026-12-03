module

public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import New.Setting.Data

/-!
# Bounds for the lower end of the range of admissible levels

The bounds for the logarithm of the lower end use the conductor and the ranges of weights
and of the principal level. They can be used to choose the level prime.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters

@[expose] public section

noncomputable section

namespace New

open NumberField Set Real Module

open CyclotomicTower.Parameters in
/-- The bounds `m log b ≤ log N₋ ≤ 24 m log b` for `log N₋ = P.logLevelMin s m κ M L`, the logarithm
of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, where `b = exp L`. The parameters `P`
consist of a modulus `q₀` and a prime `d = P.d`. The index `s` selects the multiple `q₁ = P.q₁ s` of
`q₀` and the field `E = K(ζ_{q₁})` over `K = ℚ(√-d)`, whose infinite places form the type `P.Φ s`.
Further `κ̄` is the geometric mean of the weights `κ` over these places, and `rd_E` is the root
discriminant of `E`, which is at most `q₁ d`. The hypotheses are `L ≥ 7`, `m ≥ 2`, weights in
`[1, b]`, `M` in `[b ^ 20, b ^ 22]` and `q₁ d ≤ b`. -/
lemma _root_.CyclotomicTower.Parameters.logLevelMin_mem_Icc (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (h_conductor_le : (P.q₁ s * P.d : ℕ) ≤ exp L) :
    P.logLevelMin s m κ M L ∈ Icc (m * L) (24 * m * L) := by
  have hm_real : (2 : ℝ) ≤ m := mod_cast hm
  have hm_sub : (0 : ℝ) ≤ m - 1 := by linarith
  have h_rootDiscr : rootDiscr (P.E s) ∈ Icc (1 : ℝ) (P.q₁ s * P.d : ℕ) :=
    rootDiscr_mem_Icc (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero) P.conductor_mem_differentIdeal
  set logMean : ℝ := (∑ τ : P.Φ s, log (κ τ)) / Fintype.card (P.Φ s)
  set logScaled : ℝ := log (M * rootDiscr (P.E s) / (2 * π))
  obtain ⟨h_mean_lower, h_mean_upper⟩ : logMean ∈ Icc 0 L := sum_log_div_card_mem_Icc hκ
  obtain ⟨h_scaled_lower, h_scaled_upper⟩ : logScaled ∈ Icc (19 * L) (23 * L) :=
    log_mul_div_two_pi_mem_Icc hL hM (Icc_subset_Icc_right h_conductor_le h_rootDiscr)
  change m * logMean + (m - 1) * logScaled - 15 / 2 * L ∈ Icc (m * L) (24 * m * L)
  constructor
  · calc m * L ≤ m * 0 + (m - 1) * (19 * L) - 15 / 2 * L := by nlinarith
      _ ≤ m * logMean + (m - 1) * logScaled - 15 / 2 * L := by gcongr
  · calc m * logMean + (m - 1) * logScaled - 15 / 2 * L
      _ ≤ m * L + (m - 1) * (23 * L) - 15 / 2 * L := by gcongr
      _ ≤ 24 * m * L := by linarith

end New

end
