module

public import KeyTheorems.PoincareMap.NearIsometry
public import KeyTheorems.PoincareMap.SecondMoment

/-!
# Poincaré spanning error and translate bounds

The common error bounds both the near isometry and the second moment.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

noncomputable section

namespace PoincareMap.BesselSeriesData

open Real

/-- The common error for the near isometry and the second moment. -/
def spanningError (b : ℝ) : ℝ :=
  max (nearIsometryError b) (secondMomentFactor b - 1)

/-- The common spanning error satisfies `spanningError b ≤ 6 / b ^ 4` for `1000 ≤ b`. -/
lemma spanningError_le (b : ℝ) (hb : 1000 ≤ b) :
    spanningError b ≤ 6 / b ^ 4 := by
  have hb₁ : 1 ≤ b := by linarith
  have hb_pos : 0 < b := by linarith
  let u := (b ^ 4)⁻¹
  have hu_nonneg : 0 ≤ u := by dsimp only [u]; positivity
  have hu : u ≤ 1 / 10 := by
    dsimp only [u]
    grw [← hb]
    norm_num
  have h_inv : (b ^ 6)⁻¹ ≤ u := by
    dsimp only [u]
    gcongr
    norm_num
  have h_near : nearIsometryError b ≤ 6 * u := by
    unfold nearIsometryError
    linarith
  have h_moment : secondMomentFactor b - 1 ≤ 6 * u := by
    have h_nonneg : 0 ≤ u * (1 - 6 * u) := mul_nonneg hu_nonneg (by linarith)
    have h_ratio : (1 + 4 * u) / (1 - u) ≤ 1 + 6 * u :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    simpa only [secondMomentFactor, u, div_eq_mul_inv, add_sub_cancel_left] using
      (sub_le_sub_right h_ratio 1)
  simpa only [spanningError, u, div_eq_mul_inv] using max_le h_near h_moment

/-- The logarithmic translate factor is nonnegative for `0 < ε ≤ 1 / 16`. -/
lemma spanningTranslateFactor_nonneg {ε : ℝ} (hε : 0 < ε) (h_small : ε ≤ 1 / 16) :
    0 ≤ (5 / 2 : ℝ) * (1 + log (16 * ε)⁻¹) := by
  have h_log : 0 ≤ log (16 * ε)⁻¹ := log_nonneg
    ((one_le_inv₀ (by positivity)).2 (by linarith))
  positivity

/-- The translate factor for the spanning error is bounded by
`(5 / 2) * (1 + 4 * log b)` when `0 < b`. -/
lemma spanningTranslateFactor_le (b : ℝ) (hb : 0 < b) :
    (5 / 2 : ℝ) * (1 + log (16 * spanningError b)⁻¹) ≤ 5 / 2 * (1 + 4 * log b) := by
  let ε := spanningError b
  let u := (b ^ 4)⁻¹
  have h_error : u ≤ 16 * ε := by
    have h : nearIsometryError b ≤ ε := le_max_left ..
    unfold nearIsometryError at h
    dsimp only [u]
    have h_six : 0 ≤ (b ^ 6)⁻¹ := by positivity
    have h_four : 0 ≤ (b ^ 4)⁻¹ := by positivity
    linarith
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hε_pos : 0 < ε := by linarith
  have h_log_inv : log (16 * ε)⁻¹ ≤ 4 * log b := by
    have h_inv : (16 * ε)⁻¹ ≤ b ^ 4 := calc
      _ ≤ u⁻¹ := (inv_le_inv₀ (by positivity) hu_pos).2 h_error
      _ = _ := inv_inv _
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h_inv
  linarith only [h_log_inv]

end PoincareMap.BesselSeriesData

end
