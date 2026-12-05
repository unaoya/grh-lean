module

public import Mathlib.Data.ENat.BigOperators

/-!
# Strict comparison of extended natural sums

## Relation to the literature

Source: variant of known. Mathlib's `ENat.sum_lt_sum_of_nonempty` assumes strict inequality
in every term. Finiteness of the upper terms allows strict inequality in just one term.
-/

@[expose] public section

namespace ENat

open Finset

/-- Strict monotonicity of finite sums in `ℕ∞`: if `f ≤ g` on `s`, the terms of `g` are finite and
`f b < g b` for some `b ∈ s`, then the sum of `f` is smaller than the sum of `g`. The former name
`GoodTwists.Selmer.sum_lt_sum_of_ne_top` used this comparison for finite Selmer lengths. -/
lemma sum_lt_sum_of_ne_top {α : Type*} {s : Finset α} {f g : α → ℕ∞} (h_le : ∀ a ∈ s, f a ≤ g a)
    (h_fin : ∀ a ∈ s, g a ≠ ⊤) {b : α} (hb : b ∈ s) (h_lt : f b < g b) :
    ∑ a ∈ s, f a < ∑ a ∈ s, g a := by
  classical
  have h_rest : ∑ a ∈ s.erase b, f a ≤ ∑ a ∈ s.erase b, g a :=
    sum_le_sum fun a ha ↦ h_le a (mem_of_mem_erase ha)
  rw [← add_sum_erase s f hb, ← add_sum_erase s g hb]
  refine WithTop.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ?_ h_rest) h_lt h_rest
  exact ENat.sum_ne_top.2 fun a ha ↦ h_fin a (mem_of_mem_erase ha)

end ENat

end
