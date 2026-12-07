module

public import Foundations.Analysis.General.Analysis.LaplaceAbscissa
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One-sided estimates in a window from Laplace transforms

Let `E₁, E₂` be measurable with `|Eᵢ(v)| ≤ C e^v` for `v ≥ 0`. If their Laplace transforms are
slopes of functions holomorphic on a disc of radius `3 + η` about `4` with `η > 0`, each large
window `[t, t²]` contains a point `u` with `E₁(u) - X E₂(u) ≤ e^{-t}` for every `0 ≤ X ≤ e^t`.
Cauchy's estimate controls the moments `∫₀^∞ v^k e^{-3 v} Eᵢ(v) dv`.

## Origin of the window estimate

The moment estimate for the Laplace transform yields a point in the window `[t, t²]`.
The window lemma was proved for this argument.
-/

@[expose] public section


open Complex Filter MeasureTheory Metric Set Topology

open scoped Nat Real

namespace ClassField

/-- Differentiation under the integral sign. Let `R` be measurable with `|R v| ≤ C e^v` for
`v ≥ 0`, and let `Φ s` be its transform `∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 2`. Then, for such
`s`, the function `(-v)^k R(v) e^{(1 - s) v}` is integrable on `(0, ∞)`, and its integral is the
`k`-th derivative of `Φ` at `s`. -/
lemma _root_.iteratedDeriv_laplace_eq_integral {R : ℝ → ℝ} {C : ℝ} {Φ : ℂ → ℂ} (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) (k : ℕ) (s : ℂ)
    (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ (-v) ^ k * R v * cexp ((1 - s) * v)) (Ioi 0) ∧
      iteratedDeriv k Φ s = ∫ v in Ioi (0 : ℝ), (-v) ^ k * R v * cexp ((1 - s) * v) := by
  induction k generalizing s with
  | zero => simp [integrableOn_laplace_of_abs_le hR R_le hs, Φ_eq s hs]
  | succ k ih =>
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, 2 * ε < s.re - 2 := exists_pos_mul_lt (sub_pos.2 hs) 2
    have h_nhds : {z : ℂ | 2 < z.re} ∈ 𝓝 s := (isOpen_re_gt _).mem_nhds hs
    let G (z : ℂ) (v : ℝ) : ℂ := (-v) ^ k * R v * cexp ((1 - z) * v)
    -- On `re z > 2 ε + 2` the derivative in `z` is dominated by `‖G (ε + 2)‖ / ε`, since
    -- `ε v ≤ e^{ε v}`.
    have h_dom (v : ℝ) (hv : 0 < v) (z : ℂ) (hz : 2 * ε + 2 < z.re) :
        ‖-v * G z v‖ ≤ ‖G (ε + 2) v‖ / ε := by
      have h_exp_le : v * ε * rexp ((1 - z.re) * v) ≤ rexp ((1 - (ε + 2)) * v) := by
        grw [lt_add_one (v * ε), Real.add_one_le_exp, ← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have h_norm (w : ℂ) : ‖G w v‖ = v ^ k * |R v| * rexp ((1 - w.re) * v) := by
        simp [G, abs_of_pos hv, norm_exp]
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hv.le, h_norm, h_norm, add_re,
        ofReal_re, re_ofNat, le_div_iff₀ hε]
      calc v * (v ^ k * |R v| * rexp ((1 - z.re) * v)) * ε
          = v ^ k * |R v| * (v * ε * rexp ((1 - z.re) * v)) := by ring
        _ ≤ v ^ k * |R v| * rexp ((1 - (ε + 2)) * v) := by gcongr
    have h_diff (v : ℝ) (z : ℂ) : HasDerivAt (fun z : ℂ ↦ G z v) (-v * G z v) z := by
      simpa [G, mul_comm, mul_left_comm] using
        (((hasDerivAt_id z).const_sub 1).mul_const (v : ℂ)).cexp.const_mul ((-v : ℂ) ^ k * R v)
    have h_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (G z) (volume.restrict (Ioi 0)) :=
      .mono h_nhds fun z hz ↦ (ih z hz).left.aestronglyMeasurable
    have h_bound_int : IntegrableOn (fun v : ℝ ↦ ‖G (ε + 2) v‖ / ε) (Ioi 0) :=
      (ih (ε + 2) (by simpa)).left.norm.div_const ε
    obtain ⟨h_int, h_deriv⟩ : IntegrableOn (fun v : ℝ ↦ -v * G s v) (Ioi 0) volume ∧
        HasDerivAt (fun z : ℂ ↦ ∫ v in Ioi 0, G z v) (∫ v in Ioi 0, -v * G s v) s :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le
        ((isOpen_re_gt _).mem_nhds (lt_tsub_iff_right.1 hεs)) h_meas (ih s hs).left (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi h_dom) h_bound_int
        (.of_forall fun v z _ ↦ h_diff v z)
    have h_eq : iteratedDeriv k Φ =ᶠ[𝓝 s] fun z : ℂ ↦ ∫ v in Ioi 0, G z v :=
      .mono h_nhds fun z hz ↦ (ih z hz).right
    have h_succ (v : ℝ) : (-v : ℂ) ^ (k + 1) * R v * cexp ((1 - s) * v) = -v * G s v := by
      simp [G, pow_succ', mul_assoc]
    simp only [h_succ, iteratedDeriv_succ]
    exact ⟨h_int, (h_deriv.congr_of_eventuallyEq h_eq).deriv⟩

/-- For `H > 0` the moments of `e^{-H v}` on `(0, ∞)` exist: the function `v ^ j e^{-H v}` is
integrable there, with integral `j! / H ^ (j + 1)`. -/
private lemma integrableOn_and_integral_pow_mul_exp_neg_mul {H : ℝ} (hH : 0 < H) (j : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ j * rexp (-H * v)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), v ^ j * rexp (-H * v) = j ! / H ^ (j + 1) := by
  constructor
  · have hj : (-1 : ℝ) < (j : ℝ) := (neg_lt_zero.mpr zero_lt_one).trans_le (Nat.cast_nonneg j)
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hj one_pos hH
  · have h_gamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1) (by positivity) hH
    simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h_gamma
    rw [← Nat.cast_succ, Real.rpow_natCast, one_div, inv_pow] at h_gamma
    simpa only [← neg_mul, div_eq_mul_inv] using h_gamma.trans (mul_comm _ _)

/-- Cauchy's estimate for the derivatives of the slope `(F s - F 1) / (s - 1)`, written
`dslope F 1`, at `1 + H`: if `F` is holomorphic and at most `M` in norm on the disc of radius
`H + η` about `1 + H`, the `k`-th one is at most `k! (2 M / η) / (H + η) ^ k`. Indeed
`|s - 1| ≥ η` on the boundary of the disc. -/
lemma _root_.norm_iteratedDeriv_dslope_le {F : ℂ → ℂ} {H η M : ℝ} (hH : 0 ≤ H) (hη : 0 < η)
    (hF : ∀ s ∈ closedBall (1 + H : ℂ) (H + η), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k (dslope F 1) (1 + H)‖ ≤ k ! * (2 * M / η) / (H + η) ^ k := by
  have h_one : (1 : ℂ) ∈ ball (1 + H : ℂ) (H + η) := by
    simp [dist_eq_norm, abs_of_nonneg hH, hη]
  have h_nhds : closedBall (1 + H : ℂ) (H + η) ∈ 𝓝 1 :=
    mem_of_superset (isOpen_ball.mem_nhds h_one) ball_subset_closedBall
  have h_diff : DifferentiableOn ℂ (dslope F 1) (closedBall (1 + H) (H + η)) :=
    (differentiableOn_dslope h_nhds).2 fun s hs ↦ (hF s hs).left.differentiableWithinAt
  refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity)
    (h_diff.diffContOnCl_ball le_rfl) fun s hs ↦ ?_
  have h_centre : dist (1 : ℂ) (1 + H) = H := by simp [dist_eq_norm, hH]
  have h_far : η ≤ ‖s - 1‖ := by
    linarith [dist_triangle s 1 (1 + H), mem_sphere.1 hs, dist_eq_norm s 1]
  rw [le_div_iff₀' hη]
  calc η * ‖dslope F 1 s‖ ≤ ‖(s - 1) • dslope F 1 s‖ := by grw [norm_smul, h_far]
    _ = ‖F s - F 1‖ := by rw [sub_smul_dslope]
    _ ≤ ‖F s‖ + ‖F 1‖ := norm_sub_le _ _
    _ ≤ 2 * M := by
        linarith [(hF s (sphere_subset_closedBall hs)).right,
          (hF 1 (ball_subset_closedBall h_one)).right]

/-- `|∫₀^∞ v^k e^(-3v) E(v) dv| ≤ k! (2M/η) / (3+η)^k`.
The moment is integrable. The bound follows from the Cauchy estimate for the Laplace transform,
written near `4` as `dslope F 1` with `F` holomorphic and bounded by `M` on the closed disc
of radius `3 + η` about `4`. -/
lemma _root_.laplace_moment_le {E : ℝ → ℝ} {C η M : ℝ} {F : ℂ → ℂ}
    (hE : Measurable E) (h_growth : ∀ v ≥ 0, |E v| ≤ C * rexp v) (hη : 0 < η)
    (hF : ∀ s ∈ closedBall (4 : ℂ) (3 + η), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M)
    (h_transform : dslope F 1 =ᶠ[𝓝 (4 : ℂ)]
      fun s ↦ ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v)) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * rexp (-3 * v) * E v) (Ioi 0) ∧
      |∫ v : ℝ in Ioi 0, v ^ k * rexp (-3 * v) * E v| ≤ k ! * (2 * M / η) / (3 + η) ^ k := by
  let transform (s : ℂ) := ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v)
  obtain ⟨h_int, h_deriv_integral⟩ :=
    iteratedDeriv_laplace_eq_integral (Φ := transform) hE h_growth (fun _ _ ↦ rfl) k 4 (by norm_num)
  have h_deriv := (h_transform.iteratedDeriv_eq k).trans h_deriv_integral
  have h_real (v : ℝ) : (-v : ℂ) ^ k * E v * cexp ((1 - 4) * v) =
      (-1 : ℂ) ^ k * (v ^ k * rexp (-3 * v) * E v : ℝ) := by
    push_cast
    ring_nf
  simp only [h_real] at h_int h_deriv
  rw [IntegrableOn, integrable_const_mul_iff (by simp)] at h_int
  have h_centre : (1 + (3 : ℝ) : ℂ) = 4 := by norm_num
  have h_bound := norm_iteratedDeriv_dslope_le (H := 3) (by norm_num) hη
    (by simpa only [h_centre] using hF) k
  refine ⟨by exact_mod_cast h_int.re, ?_⟩
  norm_num at h_bound
  rw [h_deriv, integral_const_mul, integral_complex_ofReal, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_real, Real.norm_eq_abs] at h_bound
  exact h_bound

/-- The bound
`0 ≤ exp (7*t - R*v) + exp (2*t - t² - v) + exp (-3*v) * (E₁ v - X * E₂ v - exp (-t))`
holds for `v > 0` if `E₁ u - X * E₂ u > exp (-t)` throughout `[t, t²]` and the given growth
bounds hold. The two exponential terms control the tails. -/
private lemma laplace_window_weight_nonneg {E₁ E₂ : ℝ → ℝ} {t X R : ℝ}
    (hR_lt : R < 4) (ht : 0 ≤ t) (hX₀ : 0 ≤ X) (h_coeff : t + t * X + 1 ≤ rexp (2 * t))
    (h_growth₁ : ∀ v ≥ 0, |E₁ v| ≤ t * rexp v)
    (h_growth₂ : ∀ v ≥ 0, |E₂ v| ≤ t * rexp v)
    (h_window : ∀ u ∈ Icc t (t ^ 2), rexp (-t) < E₁ u - X * E₂ u)
    {v : ℝ} (hv : 0 < v) :
    0 ≤ rexp (7 * t) * rexp (-R * v) + rexp (2 * t - t ^ 2) * rexp (-v) +
      rexp (-3 * v) * (E₁ v - X * E₂ v - rexp (-t)) := by
  have hL : 0 ≤ rexp (7 * t) * rexp (-R * v) := by positivity
  have hU : 0 ≤ rexp (2 * t - t ^ 2) * rexp (-v) := by positivity
  have h₁ := h_growth₁ v hv.le
  have h₂ := h_growth₂ v hv.le
  have h_small : rexp (-t) ≤ rexp v := Real.exp_le_exp.2 (by linarith [hv])
  have h_lower : -rexp (2 * t - 2 * v) ≤ rexp (-3 * v) * (E₁ v - X * E₂ v - rexp (-t)) :=
    calc -rexp (2 * t - 2 * v) = rexp (-3 * v) * (-(rexp (2 * t) * rexp v)) := by
          rw [mul_neg, ← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ rexp (-3 * v) * (-((t + t * X + 1) * rexp v)) := by gcongr
      _ ≤ rexp (-3 * v) * (E₁ v - X * E₂ v - rexp (-t)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        nlinarith [(abs_le.1 h₁).1, mul_le_mul_of_nonneg_left (abs_le.1 h₂).2 hX₀]
  by_cases h_left : v < t
  · have h_le : rexp (2 * t - 2 * v) ≤ rexp (7 * t) * rexp (-R * v) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hR_lt.le hv.le]
    linarith
  by_cases h_right : t ^ 2 < v
  · have h_le : rexp (2 * t - 2 * v) ≤ rexp (2 * t - t ^ 2) * rexp (-v) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    linarith
  have hG : 0 ≤ rexp (-3 * v) * (E₁ v - X * E₂ v - rexp (-t)) := mul_nonneg (Real.exp_nonneg _)
    (sub_nonneg.2 (h_window v ⟨le_of_not_gt h_left, le_of_not_gt h_right⟩).le)
  linarith

/-- For the indicated moment order `k`, the bound
`exp (7*t) * k! / R^(k+1) + exp (2*t - t²) * k! + k! * exp (2*t) / R^k
  < exp (-t) * k! / 3^(k+1)` compares the two tail moments and the window error with the negative
moment term. -/
private lemma laplace_window_tail_moments_lt {t R : ℝ} {k : ℕ}
    (hR : 3 < R) (ht₉ : 9 ≤ t) (hk_upper : (k : ℝ) < t ^ 2 / 9 + 1)
    (hk_log : 11 * t ≤ k * (Real.log R - Real.log 3)) :
    rexp (7 * t) * ((k ! : ℝ) / R ^ (k + 1)) + rexp (2 * t - t ^ 2) * k ! +
      (k ! : ℝ) * rexp (2 * t) / R ^ k < rexp (-t) * ((k ! : ℝ) / 3 ^ (k + 1)) := by
  have hR_pos : 0 < R := by linarith
  have ht : 0 ≤ t := by linarith
  have h_log_gap : 0 < Real.log R - Real.log 3 := sub_pos.2 (Real.log_lt_log (by norm_num) hR)
  -- Compare the three positive terms to one third of the negative term.
  have h_log3 := Real.log_three_lt_d9
  have h_third : rexp (-t) / (3 : ℝ) ^ (k + 2) =
      rexp (-t - (↑(k + 2) : ℝ) * Real.log 3) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have h_compare {a : ℝ} {j : ℕ} (h : a - j * Real.log R < -t - (↑(k + 2) : ℝ) * Real.log 3) :
      rexp a / R ^ j < rexp (-t) / (3 : ℝ) ^ (k + 2) := by
    rw [h_third, ← Real.exp_log hR_pos, ← Real.exp_nat_mul, ← Real.exp_sub]
    simpa only [Real.exp_lt_exp] using h
  have h_left_tail : rexp (7 * t) / R ^ (k + 1) < rexp (-t) / (3 : ℝ) ^ (k + 2) := by
    apply h_compare
    push_cast
    linarith only [hk_log, h_log_gap, ht₉, h_log3]
  have h_middle : rexp (2 * t) / R ^ k < rexp (-t) / (3 : ℝ) ^ (k + 2) := by
    apply h_compare
    push_cast
    linarith only [hk_log, ht₉, h_log3]
  have h_right_tail : rexp (2 * t - t ^ 2) < rexp (-t) / (3 : ℝ) ^ (k + 2) := by
    rw [h_third, Real.exp_lt_exp]
    push_cast
    nlinarith only [ht₉, hk_upper, mul_nonneg ht (sub_nonneg.2 ht₉),
      mul_le_mul_of_nonneg_right h_log3.le (by positivity : 0 ≤ (k : ℝ) + 2)]
  have h_fact : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h_sum : (k ! : ℝ) *
      (rexp (7 * t) / R ^ (k + 1) + rexp (2 * t - t ^ 2) + rexp (2 * t) / R ^ k) <
        (k ! : ℝ) * (rexp (-t) / (3 : ℝ) ^ (k + 1)) := by
    apply mul_lt_mul_of_pos_left _ h_fact
    rw [pow_succ (3 : ℝ) (k + 1), ← div_div] at h_left_tail h_middle h_right_tail
    linarith only [h_left_tail, h_middle, h_right_tail]
  convert h_sum using 1 <;> ring

private lemma exists_window_of_laplace_moments {E₁ E₂ : ℝ → ℝ} {C B R : ℝ}
    (hR : 3 < R) (hR_lt : R < 4)
    (h_growth₁ : ∀ v ≥ 0, |E₁ v| ≤ C * rexp v)
    (h_growth₂ : ∀ v ≥ 0, |E₂ v| ≤ C * rexp v)
    (h_moments₁ : ∀ k : ℕ,
      IntegrableOn (fun v : ℝ ↦ v ^ k * rexp (-3 * v) * E₁ v) (Ioi 0) ∧
        |∫ v : ℝ in Ioi 0, v ^ k * rexp (-3 * v) * E₁ v| ≤ k ! * B / R ^ k)
    (h_moments₂ : ∀ k : ℕ,
      IntegrableOn (fun v : ℝ ↦ v ^ k * rexp (-3 * v) * E₂ v) (Ioi 0) ∧
        |∫ v : ℝ in Ioi 0, v ^ k * rexp (-3 * v) * E₂ v| ≤ k ! * B / R ^ k) :
    ∀ᶠ t : ℝ in atTop, ∀ X ∈ Icc 0 (rexp t),
      ∃ u ∈ Icc t (t ^ 2), E₁ u - X * E₂ u ≤ rexp (-t) := by
  -- Fix the moment order so that the factor `(3 / R)^k` is at most `exp (-11 * t)`.
  have hR_pos : 0 < R := by linarith
  have h_log_gap : 0 < Real.log R - Real.log 3 := sub_pos.2 (Real.log_lt_log (by norm_num) hR)
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop B, eventually_ge_atTop (9 : ℝ),
    eventually_ge_atTop (99 / (Real.log R - Real.log 3))]
    with t htC htB ht₉ ht_log X ⟨hX₀, hXt⟩
  have ht : 0 ≤ t := by linarith
  let k := ⌈t ^ 2 / 9⌉₊
  have hk_lower : t ^ 2 / 9 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_upper : (k : ℝ) < t ^ 2 / 9 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_gap := (div_le_iff₀ h_log_gap).1 ht_log
  have hk_log : 11 * t ≤ k * (Real.log R - Real.log 3) := by
    calc 11 * t ≤ (t ^ 2 / 9) * (Real.log R - Real.log 3) := by
          nlinarith only [mul_le_mul_of_nonneg_right h_gap ht]
      _ ≤ _ := mul_le_mul_of_nonneg_right hk_lower h_log_gap.le
  have ht_exp : t + 1 ≤ rexp t := Real.add_one_le_exp t
  have h_coeff : t + t * X + 1 ≤ rexp (2 * t) := by
    rw [two_mul, Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left hXt ht,
      mul_le_mul_of_nonneg_right ht_exp (Real.exp_nonneg t)]
  by_contra! h_window
  -- The two exponentials dominate the negative part outside the window.
  let L (v : ℝ) := rexp (7 * t) * rexp (-R * v)
  let U (v : ℝ) := rexp (2 * t - t ^ 2) * rexp (-v)
  let G (v : ℝ) := rexp (-3 * v) * (E₁ v - X * E₂ v - rexp (-t))
  have h_nonneg (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : 0 ≤ L v + U v + G v :=
    laplace_window_weight_nonneg hR_lt ht hX₀ h_coeff
      (fun w hw ↦ (h_growth₁ w hw).trans (by gcongr))
      (fun w hw ↦ (h_growth₂ w hw).trans (by gcongr)) h_window hv
  obtain ⟨hL_int, hL_eq⟩ := integrableOn_and_integral_pow_mul_exp_neg_mul hR_pos k
  obtain ⟨hU_int, hU_eq⟩ :=
    integrableOn_and_integral_pow_mul_exp_neg_mul (by norm_num : 0 < (1 : ℝ)) k
  obtain ⟨h₃_int, h₃_eq⟩ :=
    integrableOn_and_integral_pow_mul_exp_neg_mul (by norm_num : 0 < (3 : ℝ)) k
  obtain ⟨h₁_int, h₁_eq⟩ := h_moments₁ k
  obtain ⟨h₂_int, h₂_eq⟩ := h_moments₂ k
  -- Integrate the nonnegative majorant against the k-th moment weight.
  have h_integral : 0 ≤ ∫ v : ℝ in Ioi 0, v ^ k * (L v + U v + G v) :=
    setIntegral_nonneg measurableSet_Ioi fun v hv ↦ mul_nonneg (pow_nonneg hv.le _) (h_nonneg v hv)
  let fL (v : ℝ) := rexp (7 * t) * (v ^ k * rexp (-R * v))
  let fU (v : ℝ) := rexp (2 * t - t ^ 2) * (v ^ k * rexp (-1 * v))
  let f₁ (v : ℝ) := v ^ k * rexp (-3 * v) * E₁ v
  let f₂ (v : ℝ) := X * (v ^ k * rexp (-3 * v) * E₂ v)
  let f₃ (v : ℝ) := rexp (-t) * (v ^ k * rexp (-3 * v))
  have h_weight (v : ℝ) :
      v ^ k * (L v + U v + G v) = ((fL + fU) + (f₁ - f₂ - f₃)) v := by
    simp only [Pi.add_apply, Pi.sub_apply, L, U, G, fL, fU, f₁, f₂, f₃, neg_one_mul]
    ring
  have hL_int' : IntegrableOn fL (Ioi 0) := hL_int.const_mul _
  have hU_int' : IntegrableOn fU (Ioi 0) := hU_int.const_mul _
  have h₁_int' : IntegrableOn f₁ (Ioi 0) := h₁_int
  have h₂_int' : IntegrableOn f₂ (Ioi 0) := h₂_int.const_mul _
  have h₃_int' : IntegrableOn f₃ (Ioi 0) := h₃_int.const_mul _
  simp_rw [h_weight] at h_integral
  rw [integral_add' (hL_int'.add hU_int') ((h₁_int'.sub h₂_int').sub h₃_int'),
    integral_add' hL_int' hU_int', integral_sub' (h₁_int'.sub h₂_int') h₃_int',
    integral_sub' h₁_int' h₂_int'] at h_integral
  simp only [fL, fU, f₁, f₂, f₃, integral_const_mul, hL_eq, hU_eq, h₃_eq, one_pow, div_one]
    at h_integral
  have h₁_le := (abs_le.1 h₁_eq).2
  have h₂_ge := (abs_le.1 h₂_eq).1
  have h_moment_sum :
      (∫ v : ℝ in Ioi 0, v ^ k * rexp (-3 * v) * E₁ v) -
        X * (∫ v : ℝ in Ioi 0, v ^ k * rexp (-3 * v) * E₂ v) ≤
          (k ! : ℝ) * rexp (2 * t) / R ^ k := by
    calc _ ≤ (k ! : ℝ) * B / R ^ k - X * (-(k ! * B / R ^ k)) := by gcongr
      _ = (k ! : ℝ) * (B + B * X) / R ^ k := by ring
      _ ≤ _ := by
        gcongr
        calc B + B * X ≤ t + t * X := by gcongr
          _ ≤ rexp (2 * t) := by linarith
  -- The resulting upper bound is strictly smaller than the negative moment term.
  have h_scaled := laplace_window_tail_moments_lt hR ht₉ hk_upper hk_log
  linarith only [h_integral, h_moment_sum, h_scaled]

/-- If near `4` both transforms `∫₀^∞ Eᵢ(v) e^{(1-s)v} dv` are slopes of functions holomorphic on a disc of
radius `3 + η` about `4`, then for large `t` each `X ∈ [0, e^t]` has a point `u ∈ [t, t²]` with
`E₁(u) - X E₂(u) ≤ e^{-t}`. The functions `Eᵢ` are measurable and grow at most as `C e^v`. -/
lemma _root_.eventually_exists_window_laplace_sub_mul_le {E₁ E₂ : ℝ → ℝ} {F₁ F₂ : ℂ → ℂ} {C η : ℝ}
    (hη : 0 < η)
    (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (h_growth₁ : ∀ v ≥ 0, |E₁ v| ≤ C * rexp v) (h_growth₂ : ∀ v ≥ 0, |E₂ v| ≤ C * rexp v)
    (hF₁ : ∀ s ∈ closedBall (4 : ℂ) (3 + η), DifferentiableAt ℂ F₁ s)
    (hF₂ : ∀ s ∈ closedBall (4 : ℂ) (3 + η), DifferentiableAt ℂ F₂ s)
    (h_transform₁ : dslope F₁ 1 =ᶠ[𝓝 (4 : ℂ)]
      fun s ↦ ∫ v : ℝ in Ioi 0, E₁ v * cexp ((1 - s) * v))
    (h_transform₂ : dslope F₂ 1 =ᶠ[𝓝 (4 : ℂ)]
      fun s ↦ ∫ v : ℝ in Ioi 0, E₂ v * cexp ((1 - s) * v)) :
    ∀ᶠ t : ℝ in atTop, ∀ X ∈ Icc 0 (rexp t),
      ∃ u ∈ Icc t (t ^ 2), E₁ u - X * E₂ u ≤ rexp (-t) := by
  let η' := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ η := min_le_left _ _
  have hη'_lt : η' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h_disc : closedBall (4 : ℂ) (3 + η') ⊆ closedBall 4 (3 + η) :=
    closedBall_subset_closedBall (by gcongr)
  have h_bound {F : ℂ → ℂ} (hF : ∀ s ∈ closedBall (4 : ℂ) (3 + η), DifferentiableAt ℂ F s) :
      ∃ M : ℝ, ∀ s ∈ closedBall (4 : ℂ) (3 + η'), ‖F s‖ ≤ M :=
    (isCompact_closedBall (4 : ℂ) (3 + η')).exists_bound_of_continuousOn
      (fun s hs ↦ (hF s (h_disc hs)).continuousAt.continuousWithinAt)
  obtain ⟨M₁, hM₁⟩ := h_bound hF₁
  obtain ⟨M₂, hM₂⟩ := h_bound hF₂
  refine exists_window_of_laplace_moments (R := 3 + η') (B := 2 * max M₁ M₂ / η')
    (by linarith) (by linarith) h_growth₁ h_growth₂ ?_ ?_
  · exact laplace_moment_le hE₁ h_growth₁ hη'_pos
      (fun s hs ↦ ⟨hF₁ s (h_disc hs), (hM₁ s hs).trans (le_max_left _ _)⟩) h_transform₁
  · exact laplace_moment_le hE₂ h_growth₂ hη'_pos
      (fun s hs ↦ ⟨hF₂ s (h_disc hs), (hM₂ s hs).trans (le_max_right _ _)⟩) h_transform₂

end ClassField
