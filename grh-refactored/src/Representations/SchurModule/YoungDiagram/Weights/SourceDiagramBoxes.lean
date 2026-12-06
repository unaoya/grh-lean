module

public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-! # Box bound for the source diagram -/

@[expose] public section


namespace SchurModule

open Finset

/-- In the columns below the initial rank, only height one contributes boxes.
The total at each place is at most the long-row excess allowance `a`. -/
lemma sum_height_mul_columnCountsAt_le
    {Φ : Type*} [DecidableEq Φ] (k t gap a : ℕ) (aPlaces : Finset Φ)
    (firstWeight : Φ → ℕ) (v : Φ) {rank : ℕ} (h_rank : rank = k) :
    ∑ h ∈ range rank,
      h * columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a) v h ≤ a := by
  subst rank
  have h_zero (h : ℕ) (h_lt : h ∈ range k) (h_ne : h ≠ 1) :
      h * columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a) v h = 0 := by
    rw [columnCountsAt, columnCountAt_eq_zero_of_lt_rank _ _ _ _ _ h_ne (mem_range.1 h_lt), mul_zero]
  rw [sum_eq_ite 1 h_zero, one_mul, columnCountsAt, columnCountAt_one]
  by_cases hk : 1 < k
  · by_cases hv : v ∈ aPlaces <;> simp [firstRowExcessAt, hk, hv]
  · simp [hk]

end SchurModule

end
