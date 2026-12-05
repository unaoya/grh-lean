module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# The lower bound for the root discriminant
-/

@[expose] public section

namespace NumberFields

open NumberField Real

/-- The root discriminant of a number field is at least `1`. -/
lemma one_le_rootDiscr (K : Type*) [Field K] [NumberField K] : 1 ≤ rootDiscr K := by
  have h_one : (1 : ℝ) ≤ |(discr K : ℝ)| := mod_cast Int.one_le_abs (discr_ne_zero K)
  rw [rootDiscr_def, Int.cast_abs]
  exact one_le_rpow h_one (by positivity)

end NumberFields
