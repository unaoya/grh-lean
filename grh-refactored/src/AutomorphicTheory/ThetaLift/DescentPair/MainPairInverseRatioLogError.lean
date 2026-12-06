module

public import Mathlib.Basic.Real.Basic

/-! # Logarithmic allowances in a main-pair inverse ratio -/

@[expose] public section

namespace ThetaLift

/-- The main-pair inverse ratio costs an untwisted norm, a choice of
projection, two auxiliary ratios and two conjugate test-form multipliers. -/
abbrev mainPairInverseRatioLogError
    (norm projection auxiliary testForm : ℝ) : ℝ :=
  norm + projection + 2 * auxiliary + 2 * testForm

end ThetaLift
