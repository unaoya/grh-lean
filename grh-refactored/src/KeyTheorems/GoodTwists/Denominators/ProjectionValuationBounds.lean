module

public import KeyTheorems.GoodTwists.Denominators.RibetOperators

/-!
# Valuation bounds for projection denominators

## Relation to the literature

Source: undetermined.
-/

@[expose] public section



namespace GoodTwists.Selmer

open scoped ENNReal

/-- The valuation budget per unit rank, including the stabilizer term in addition to the
projection costs. This is the component form used by `AdmissibleData.projectionDenominatorValuationBound`. -/
def projectionDenominatorValuationBudget
    (length : ℕ) (sel ram localDefect : NNReal) (error stabilizerValuation : ℕ) : NNReal :=
  localDefect + sel + 2 * length * ram + error + stabilizerValuation

/-- The lift valuation and stabilizer costs are at most the rank times the projection budget. -/
theorem liftValuationBound_add_stabilizer_le
    {rank length lengthBound : ℕ} (hrank : 1 ≤ rank) (hlength : length ≤ lengthBound)
    {sel ram : ℝ≥0∞} {selBound ramBound : NNReal}
    (hsel : sel ≤ selBound) (hram : ram ≤ ramBound)
    (localDefect : NNReal) (error stabilizerValuation : ℕ) :
    liftValuationBound rank length ram sel localDefect error + stabilizerValuation ≤
      rank * projectionDenominatorValuationBudget lengthBound selBound ramBound
        localDefect error stabilizerValuation := by
  have h_one : (1 : ℝ≥0∞) ≤ rank := Nat.one_le_cast.2 hrank
  unfold liftValuationBound
  calc
    _ ≤ (selBound : ℝ≥0∞) + 2 * lengthBound * ramBound + rank * localDefect + error +
        stabilizerValuation := by gcongr
    _ = rank * (localDefect : ℝ≥0∞) + 1 *
        ((selBound : ℝ≥0∞) + 2 * lengthBound * ramBound + error + stabilizerValuation) := by ring
    _ ≤ rank * (localDefect : ℝ≥0∞) + rank *
        ((selBound : ℝ≥0∞) + 2 * lengthBound * ramBound + error + stabilizerValuation) := by gcongr
    _ = _ := by
      simp [projectionDenominatorValuationBudget, mul_add, add_assoc]

end GoodTwists.Selmer
