module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Sums over intervals of natural numbers

## Relation to the literature

Source: known. The sum of an arithmetic progression is its length times its mean.
-/

@[expose] public section

namespace Finset

/-- An interval of length `2 * u + 1` starting at `k` has mean `k + u`. -/
lemma sum_Ico_odd_length_cast (k u : ℕ) :
    ∑ i ∈ Ico k (k + (2 * u + 1)), (i : ℝ) = (2 * u + 1) * (k + u) := by
  have h_gauss : (∑ i ∈ range (2 * u + 1), i) * 2 = (2 * u + 1) * (2 * u) :=
    sum_range_id_mul_two (2 * u + 1)
  rw [← Nat.cast_sum _ fun i : ℕ ↦ i, sum_Ico_eq_sum_range, add_tsub_cancel_left,
    sum_add_distrib, sum_const, card_range, smul_eq_mul]
  norm_cast
  linarith

end Finset

end
