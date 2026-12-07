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
  have h_near : nearIsometryError b ≤ 6 * u :=
    (nearIsometryError_le b hb).trans (by linarith)
  have h_moment : secondMomentFactor b - 1 ≤ 6 * u := by
    have h_nonneg : 0 ≤ u * (1 - 6 * u) := mul_nonneg hu_nonneg (by linarith)
    have h_ratio : (1 + 4 * u) / (1 - u) ≤ 1 + 6 * u :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    simpa only [secondMomentFactor, u, div_eq_mul_inv, add_sub_cancel_left] using
      (sub_le_sub_right h_ratio 1)
  simpa only [spanningError, u, div_eq_mul_inv] using max_le h_near h_moment

private lemma six_div_pow_four_le_inv_eight_mul_sq {b : ℝ} (hb : 1000 ≤ b) :
    6 / b ^ 4 ≤ (8 * b ^ 2)⁻¹ := by
  have h_pos : 0 < b := by linarith
  have h_sq : 48 ≤ b ^ 2 := by nlinarith [sq_nonneg (b - 1000)]
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right h_sq (pow_nonneg h_pos.le 2)]

/-- The spanning error is at most `1 / (8 b²)` for the large size parameter. -/
lemma spanningError_le_inv_eight_mul_sq (b : ℝ) (hb : 1000 ≤ b) :
    spanningError b ≤ (8 * b ^ 2)⁻¹ :=
  (spanningError_le b hb).trans (six_div_pow_four_le_inv_eight_mul_sq hb)

/-- Under the inverse-power and logarithmic bounds, the sum of the isometry loss and the
weighted source loss is at most `4 / b²`. -/
lemma sixteen_mul_add_mul_le_four_div_sq {b ε proportion factor : ℝ}
    (hb : 1000 ≤ b) (hε : ε ≤ (8 * b ^ 2)⁻¹) (hproportion_nonneg : 0 ≤ proportion)
    (hproportion : proportion ≤ (b ^ 8)⁻¹)
    (hfactor : factor ≤ 5 * log (1 + 2 * b ^ 2)) :
    16 * ε + proportion * factor ≤ 4 / b ^ 2 := by
  have h_b_pos : 0 < b := by linarith
  have h_near : 16 * ε ≤ 2 / b ^ 2 := calc
    _ ≤ 16 * (8 * b ^ 2)⁻¹ := by gcongr
    _ = _ := by ring
  have h_log : log (1 + 2 * b ^ 2) ≤ 2 * b ^ 2 := by
    simpa only [add_sub_cancel_left] using
      log_le_sub_one_of_pos (show 0 < 1 + 2 * b ^ 2 by positivity)
  have h_large : 5 ≤ b ^ 4 :=
    (show 5 ≤ b by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have h_source : proportion * factor ≤ 2 / b ^ 2 := calc
    _ ≤ proportion * (5 * (2 * b ^ 2)) :=
      mul_le_mul_of_nonneg_left (hfactor.trans (mul_le_mul_of_nonneg_left h_log (by norm_num)))
        hproportion_nonneg
    _ ≤ (b ^ 8)⁻¹ * (5 * (2 * b ^ 2)) := mul_le_mul_of_nonneg_right hproportion (by positivity)
    _ = 10 / b ^ 6 := by field
    _ ≤ 2 / b ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right h_large (pow_nonneg h_b_pos.le 2)]
  exact (add_le_add h_near h_source).trans_eq (by ring)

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
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have h_near : u ≤ ε := (inv_pow_four_le_nearIsometryError b hb).trans (le_max_left ..)
  have hε_pos : 0 < ε := hu_pos.trans_le h_near
  have h_error : u ≤ 16 * ε := by linarith
  have h_log_inv : log (16 * ε)⁻¹ ≤ 4 * log b := by
    have h_inv : (16 * ε)⁻¹ ≤ b ^ 4 := calc
      _ ≤ u⁻¹ := (inv_le_inv₀ (by positivity) hu_pos).2 h_error
      _ = _ := inv_inv _
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h_inv
  linarith only [h_log_inv]

end PoincareMap.BesselSeriesData

end
