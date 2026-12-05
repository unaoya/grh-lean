module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Sums on filtered multisets

## Relation to the literature

Source: known. Counting the selected terms and summing a constant on the same terms agree,
with multiplicity in each count.
-/

@[expose] public section

namespace Multiset

/-- Summing a constant on the entries that satisfy `P` amounts to adding it once for each
occurrence in the filtered multiset. -/
lemma card_filter_nsmul_eq_sum_map_ite {α A : Type*} [AddCommMonoid A]
    (s : Multiset α) (P : α → Prop) [DecidablePred P] (c : A) :
    (s.filter P).card • c = (s.map fun a ↦ if P a then c else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : P a <;> simp [ha, ← ih, add_nsmul, one_nsmul, add_comm]

end Multiset

end
