module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Weighted floor errors

## Relation to the literature

Source: known.
-/

@[expose] public section

namespace Analysis

open Finset

/-- The weighted difference between the gains and the floors of the gains minus the losses
is bounded by the weighted losses plus the sum of the nonnegative weights. -/
lemma sum_mul_sub_sum_floor_sub_mul_le {α : Type*} (U : Finset α) (gain loss weight : α → ℝ)
    (hw : ∀ x ∈ U, 0 ≤ weight x) :
    (∑ x ∈ U, gain x * weight x) - (∑ x ∈ U, (⌊gain x - loss x⌋ : ℝ) * weight x) ≤
      (∑ x ∈ U, loss x * weight x) + ∑ x ∈ U, weight x := by
  calc
    _ = ∑ x ∈ U, (gain x - (⌊gain x - loss x⌋ : ℝ)) * weight x := by
      rw [← sum_sub_distrib]
      simp only [sub_mul]
    _ ≤ ∑ x ∈ U, (loss x + 1) * weight x := by
      refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (hw x hx)
      have h_floor := Int.sub_one_lt_floor (gain x - loss x)
      linarith
    _ = _ := by simp only [add_mul, one_mul, sum_add_distrib]

end Analysis

end
