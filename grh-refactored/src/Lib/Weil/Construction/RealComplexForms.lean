module

public import Lib.General.Topology

/-!
# Continuous real-complex forms

This module defines complex-valued continuous forms that are real-linear in their first variable
and complex-linear in their second. The theta-function dictionary and Appell–Humbert theory use
this type for forms on finite-dimensional complex spaces.
-/

@[expose] public section

namespace New

/-- The continuous complex-valued forms B(u, v) on V that are real-linear in u and
complex-linear in v. -/
abbrev RealComplexForm (V : Type*) [FinComplexSpace V] : Type _ := V →L[ℝ] V →L[ℂ] ℂ

end New
