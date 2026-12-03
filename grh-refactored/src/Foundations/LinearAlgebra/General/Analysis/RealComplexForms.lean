module

public import Foundations.LinearAlgebra.General.Topology

/-!
# Continuous real-complex forms

A real-complex form on `V` is an element of `V →L[ℝ] V →L[ℂ] ℂ`.
-/

open MatrixAlgebra

@[expose] public section

namespace MatrixAlgebra

/-- The continuous complex-valued forms B(u, v) on V that are real-linear in u and
complex-linear in v. -/
abbrev RealComplexForm (V : Type*) [FinComplexSpace V] : Type _ := V →L[ℝ] V →L[ℂ] ℂ

end MatrixAlgebra
