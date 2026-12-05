module

public import Mathlib.Basic.ENNReal.Operations

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The residual valuation cost of the Ribet element

The cost bounds the contributions from the odd classes, the tame level places and the
separation of the test points after taking out the ramification term.
-/

@[expose] public section

namespace GoodTwists.Selmer

open ENNReal

/-- The residual valuation cost of the Ribet element. Each character pays for the odd
classes and the tame level places. The factor `2 * groupVal` clears the two group-order
multipliers. The final two terms pay for the test points and character separation. -/
def ribetError (stringLength levelPlaces oddVal groupVal separation budget : ℕ) : ℕ :=
  stringLength * oddVal + 2 * levelPlaces * stringLength * groupVal +
    2 * groupVal + ((4 * stringLength + 1) * budget + separation)

/-- The residual cost bounds the character terms after the ramification cost has been set aside. -/
lemma characterCost_add_groupVal_le {t k nTest nDetect levelPlaces oddVal groupVal separation budget : ℕ}
    (h_points : (k + nTest) * separation ≤ budget)
    (h_detect : nDetect ≤ 2 * (k + nTest)) {tame ram : ℝ≥0∞}
    (h_tame : tame ≤ 2 * ram + 2 * levelPlaces * groupVal) :
    t * oddVal + t * (tame + 2 * nDetect * separation) + (k + 1) * separation + 2 * groupVal ≤
      2 * t * ram + ribetError t levelPlaces oddVal groupVal separation budget := by
  have h_sep : t * (2 * nDetect * separation) + (k + 1) * separation ≤
      (4 * t + 1) * budget + separation := calc
    _ ≤ t * (2 * (2 * (k + nTest)) * separation) + (k + nTest + 1) * separation := by
      gcongr
      exact k.le_add_right nTest
    _ = (4 * t + 1) * ((k + nTest) * separation) + separation := by ring
    _ ≤ _ := by gcongr
  calc
    _ = t * oddVal + t * tame + 2 * groupVal +
        (t * (2 * nDetect * separation) + (k + 1) * separation : ℕ) := by
      push_cast
      ring
    _ ≤ t * oddVal + t * (2 * ram + 2 * levelPlaces * groupVal) + 2 * groupVal +
        ((4 * t + 1) * budget + separation : ℕ) := by gcongr
    _ = _ := by
      simp only [ribetError]
      push_cast
      ring

end GoodTwists.Selmer
