module

public import Foundations.LinearAlgebra.Adelic.Unitary.SignCount
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Counts of negative signs

Negating a sign vector complements its negative entries, and the counts add under disjoint union.
-/

namespace MatrixAlgebra.Exchange
end MatrixAlgebra.Exchange

@[expose] public section

namespace MatrixAlgebra.Exchange
open NumberFields.Exchange

open Finset Fintype Equiv Matrix

variable {α β : Type*} [Fintype α] [Fintype β] (a : α → ℤˣ) {b : β → ℤˣ}

attribute [local simp] negCount

lemma negCount_neg_add : negCount (-a) + negCount a = Fintype.card α := by
  simp [← Int.units_ne_iff_eq_neg, card_subtype_le]

@[simp]
lemma negCount_sumElim : negCount (a ⊕ᵥ b) = negCount a + negCount b :=
  (card_congr subtypeSum).trans card_sum

end MatrixAlgebra.Exchange
