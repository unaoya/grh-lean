module

public import Foundations.Analysis.General.Analysis.HolomorphicIntegrals

/-! # The complex exponential formula for the real Fourier character -/

open Analysis MatrixAlgebra

@[expose] public section

namespace Analysis

open Complex LinearMap Submodule FourierTransform
open scoped Real


@[simp]
lemma coe_fourierChar_eq_exp (t : ℝ) : 𝐞 t = exp (2 * π * I * t) := by
  simp [Real.fourierChar_apply, mul_right_comm]

end Analysis
