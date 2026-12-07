module

public import Mathlib.Analysis.MellinTransform

/-! # Bounds and substitutions for Mellin transforms -/

@[expose] public section

open Complex Filter MeasureTheory Real Set


variable {s : ℂ}

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then at every `s` with
`re s > 0` the Mellin integral of `f` converges absolutely and `mellin f` is differentiable at
`s`. -/
lemma mellinConvergent_and_differentiableAt_of_norm_le_exp {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) (hs : 0 < s.re) :
    MellinConvergent f s ∧ DifferentiableAt ℂ (mellin f) s := by
  -- `f` decays exponentially at `∞` and is bounded on `(0, ∞)`.
  have h_bdd (x : ℝ) : ∀ᶠ t in nhdsWithin x (Ioi 0), ‖f t‖ ≤ |D| :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      grw [h_bound t ht, le_abs_self D, exp_le_one_iff.2 (neg_nonpos.2 ht.le), mul_one]
  have h_top : f =O[atTop] fun t ↦ rexp (-1 * t) :=
    .of_bound D ((eventually_gt_atTop 0).mono fun t ht ↦ by simpa using h_bound t ht)
  have h_zero : f =O[nhdsWithin 0 (Ioi 0)] fun t ↦ t ^ (-0 : ℝ) :=
    .of_bound |D| (by simpa using h_bdd 0)
  have h_loc : LocallyIntegrableOn f (Ioi 0) := fun x _ ↦ (volume.finiteAt_nhdsWithin x _)
    |>.integrableAtFilter h_meas.stronglyMeasurable.stronglyMeasurableAtFilter ⟨|D|, h_bdd x⟩
  exact ⟨mellinConvergent_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs,
    mellin_differentiableAt_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs⟩

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then its Mellin
transform is holomorphic in `re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma mellin_differentiableOn_and_bounded_of_norm_le_exp {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) :
    DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  -- In the strip the integrand is at most the sum of those at `z = 1/2` (which serves for
  -- `t ≤ 1`) and at `z = 2` (for `t ≥ 1`).
  obtain ⟨h_half, -⟩ := mellinConvergent_and_differentiableAt_of_norm_le_exp (s := 2⁻¹) h_bound h_meas (by simp)
  obtain ⟨h_two, -⟩ := mellinConvergent_and_differentiableAt_of_norm_le_exp (s := 2) h_bound h_meas (by simp)
  have h_integrand (z : ℂ) (hz : z.re ∈ Icc (2⁻¹ : ℝ) 2) (t : ℝ) (ht : 0 < t) :
      ‖(t : ℂ) ^ (z - 1) • f t‖ ≤
        ‖(t : ℂ) ^ ((2⁻¹ : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖ := by
    have h_pow : t ^ (z.re - 1) ≤ t ^ ((2⁻¹ : ℝ) - 1) + t ^ ((2 : ℝ) - 1) := by
      obtain h | h := le_total t 1
      · exact le_add_of_le_of_nonneg
          (rpow_le_rpow_of_exponent_ge ht h (by linarith [hz.1])) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (rpow_le_rpow_of_exponent_le h (by linarith [hz.2]))
    simpa [norm_cpow_eq_rpow_re_of_pos ht, ← add_mul] using
      mul_le_mul_of_nonneg_right h_pow (norm_nonneg (f t))
  exact ⟨fun z hz ↦
      (mellinConvergent_and_differentiableAt_of_norm_le_exp h_bound h_meas hz).2.differentiableWithinAt,
    _, fun z hz ↦ norm_integral_le_of_norm_le (h_half.norm.add h_two.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioi (h_integrand z hz))⟩

/-- By the substitution `u = t²`, the Mellin transform of `t ^ k F(t²)` at `s` is half that of
`F` at `(s + k) / 2`. -/
lemma mellin_pow_mul_comp_sq (F : ℝ → ℂ) (k : ℕ) (s : ℂ) :
    mellin (fun t : ℝ ↦ t ^ k * F (t ^ 2)) s = mellin F ((s + k) / 2) / 2 := by
  trans mellin (fun t : ℝ ↦ F (t ^ 2)) (s + k)
  · simpa using mellin_cpow_smul (fun t : ℝ ↦ F (t ^ 2)) s k
  · simpa [field] using mellin_comp_rpow F (s + k) 2

/-- For `b, r > 0` with `1 / (b r) = r`, the map `u ↦ 1 / (b u)` takes the interval `(0, r)` onto
`(r, ∞)`. -/
lemma Set.image_inv_const_mul_Ioo {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (h_fix : (b * r)⁻¹ = r) :
    (fun u : ℝ ↦ (b * u)⁻¹) '' Ioo 0 r = Ioi r := by
  ext v
  refine ⟨?_, fun (hv : r < v) ↦ ?_⟩
  · rintro ⟨u, ⟨hu, hur⟩, rfl⟩
    exact h_fix.ge.trans_lt (inv_strictAnti₀ (by positivity) (by gcongr))
  have hv_pos : 0 < v := hr.trans hv
  exact ⟨(b * v)⁻¹, ⟨by positivity, (inv_strictAnti₀ (by positivity) (by gcongr)).trans_eq h_fix⟩,
    by field⟩
