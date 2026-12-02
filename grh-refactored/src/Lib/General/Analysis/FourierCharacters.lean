module

public import Lib.General.Analysis.HolomorphicIntegrals

/-! # The complex exponential formula for the real Fourier character -/

@[expose] public section

namespace New

open Complex LinearMap Submodule FourierTransform
open scoped Real

instance : SMulCommClass ℂ ℝ ℂ := inferInstance

@[simp]
lemma coe_fourierChar_eq_exp (t : ℝ) : 𝐞 t = exp (2 * π * I * t) := by
  simp [Real.fourierChar_apply, mul_right_comm]

end New
