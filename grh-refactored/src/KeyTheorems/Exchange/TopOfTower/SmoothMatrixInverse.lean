module

public import Foundations.PowerSeries.General.Analysis.MeanValueAndTaylor

/-!
# Smooth cutoff of complex matrix inversion

## Relation to the literature

Source: undetermined. A general fact on smooth cutoff of complex matrix inversion; no reference is
recorded here.
-/

open Analysis FormalSeries MatrixAlgebra

@[expose] public section


namespace Exchange

open Matrix Complex ContDiff Filter Norms.Elementwise

variable {b : Type} [Fintype b] [DecidableEq b]

/-- For an invertible base matrix, the cutoff argument is three times the ratio of the
squared determinant norms minus one. The transition runs from one third to two thirds
of the base squared norm. The former name `matrixInverseCutoffArg` referred to its use
in a smooth cutoff for the inverse. -/
noncomputable def detNormSqRatioCutoffArg (A₀ A : Matrix b b ℂ) : ℝ :=
  3 * Complex.normSq A.det / Complex.normSq A₀.det - 1

/-- The inverse multiplied by a smooth cutoff that vanishes around singular matrices. -/
noncomputable def smoothMatrixInverse (A₀ A : Matrix b b ℂ) : Matrix b b ℂ :=
  Real.smoothTransition (detNormSqRatioCutoffArg A₀ A) • A⁻¹

private lemma contDiff_matrixDet : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ A.det) := by
  simp only [det_apply]
  fun_prop

private lemma contDiff_matrixDetNormSq : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ Complex.normSq A.det) := by
  have re_smooth : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ A.det.re) :=
    (Complex.reCLM.contDiff : ContDiff ℝ ∞ Complex.re).comp contDiff_matrixDet
  have im_smooth : ContDiff ℝ ∞ (fun A : Matrix b b ℂ ↦ A.det.im) :=
    (Complex.imCLM.contDiff : ContDiff ℝ ∞ Complex.im).comp contDiff_matrixDet
  simpa only [Complex.normSq_apply] using (re_smooth.mul re_smooth).add (im_smooth.mul im_smooth)

private lemma contDiffAt_matrixInverse {A : Matrix b b ℂ} (hA : A.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun B : Matrix b b ℂ ↦ B⁻¹) A := by
  have adjugate_smooth : ContDiffAt ℝ ∞ (fun B : Matrix b b ℂ ↦ B.adjugate) A := by
    refine contDiffAt_pi.2 fun i : b ↦ contDiffAt_pi.2 fun j : b ↦ ?_
    simp only [adjugate_apply, det_apply, updateRow_apply, Finset.prod_ite]
    fun_prop
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (contDiff_matrixDet.contDiffAt.inv hA).smul adjugate_smooth

/-- The cutoff makes inversion smooth globally and leaves it unchanged near the base matrix. -/
lemma smoothMatrixInverse_spec {A₀ : Matrix b b ℂ} (hdet : A₀.det ≠ 0) :
    ContDiff ℝ ∞ (smoothMatrixInverse A₀) ∧
      smoothMatrixInverse A₀ =ᶠ[nhds A₀] fun A : Matrix b b ℂ ↦ A⁻¹ := by
  have arg_smooth : ContDiff ℝ ∞ (detNormSqRatioCutoffArg A₀) :=
    (((contDiff_const (c := (3 : ℝ))).mul contDiff_matrixDetNormSq).div_const
      (Complex.normSq A₀.det)).sub contDiff_const
  refine ⟨contDiff_iff_contDiffAt.2 fun A ↦ ?_, ?_⟩
  · by_cases hA : A.det = 0
    · have h_neg : detNormSqRatioCutoffArg A₀ A < 0 := by simp [detNormSqRatioCutoffArg, hA]
      refine (contDiffAt_const (c := (0 : Matrix b b ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [arg_smooth.continuous.continuousAt.eventually_lt continuousAt_const h_neg]
        with B hB
      simp [smoothMatrixInverse, Real.smoothTransition.zero_of_nonpos hB.le]
    · exact (Real.smoothTransition.contDiff.comp arg_smooth).contDiffAt.smul (contDiffAt_matrixInverse hA)
  · have h_base : 1 < detNormSqRatioCutoffArg A₀ A₀ := by
      unfold detNormSqRatioCutoffArg
      rw [mul_div_cancel_right₀ _ (Complex.normSq_pos.2 hdet).ne']
      norm_num
    filter_upwards [continuousAt_const.eventually_lt arg_smooth.continuous.continuousAt h_base]
      with B hB
    simp [smoothMatrixInverse, Real.smoothTransition.one_of_one_le hB.le]

end Exchange
