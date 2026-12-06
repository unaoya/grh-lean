module

public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-! # Bounds on source column counts -/

@[expose] public section


namespace SchurModule

/-- Three times the initial lift weight plus the number of height-one columns is bounded by
the same quantity with the height-one count replaced by the long-row excess allowance `a`. -/
lemma liftWeight_add_columnCountsAt_one_le
    {Φ : Type*} [DecidableEq Φ] (k t gap a : ℕ) (aPlaces : Finset Φ)
    (firstWeight : Φ → ℕ) (v : Φ) (liftWeight b : ℝ)
    (h_weight : 3 * liftWeight + a ≤ b ^ 2) :
    3 * liftWeight + columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a) v 1 ≤ b ^ 2 := by
  have h_count : firstRowExcessAt aPlaces a v ≤ a := by
    by_cases hv : v ∈ aPlaces <;> simp [firstRowExcessAt, hv]
  simpa only [columnCountsAt, columnCountAt_one] using
    (add_le_add (le_rfl : 3 * liftWeight ≤ 3 * liftWeight)
      (Nat.cast_le.2 h_count : (firstRowExcessAt aPlaces a v : ℝ) ≤ a)).trans h_weight

end SchurModule

end
