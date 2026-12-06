module

public import Representations.DiscreteSeries.HarishChandra.Parameters
public import Representations.DiscreteSeries.YoungDiagram.General.GridIndices

/-!
# Ordered matchings of grid indices

Two numbered sign vectors of the same size and with the same negative count
can be matched in increasing order within each sign. The two grids use this
matching on the diagonal after adding one point to the smaller grid.

## Relation to the literature

Source: undetermined.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

namespace DiscreteSeries

open Exchange

/-- Match the two sign vectors in the orders given by `left` and `right`, pairing
indices of the same sign by their increasing ranks. -/
def orderedSignMatching {I J : Type*} [Fintype I] [Fintype J] {r s : ℕ}
    (left : I ≃ Fin r) (right : J ≃ Fin s) {a : I → ℤˣ} {b : J → ℤˣ}
    (h_card : Fintype.card I = Fintype.card J) (h_neg : negCount a = negCount b) : I ≃ J :=
  let := LinearOrder.lift' left left.injective
  let := LinearOrder.lift' right right.injective
  equivOfNegCountEq h_card h_neg

/-- The ordered matching preserves the sign of every index. -/
lemma orderedSignMatching_spec {I J : Type*} [Fintype I] [Fintype J] {r s : ℕ}
    (left : I ≃ Fin r) (right : J ≃ Fin s) {a : I → ℤˣ} {b : J → ℤˣ}
    (h_card : Fintype.card I = Fintype.card J) (h_neg : negCount a = negCount b) :
    b ∘ orderedSignMatching left right h_card h_neg = a :=
  let := LinearOrder.lift' left left.injective
  let := LinearOrder.lift' right right.injective
  equivOfNegCountEq_spec h_card h_neg

/-- Match the diagonal grid indices with an extra point on the smaller grid. The map is
the identity at stage zero and the inverse of the supplied matching at each successor. -/
def gridDiagonalEquivAt {I : Type} (t : ℕ)
    (matching : ∀ j : ℕ, GridNodeIndex I t true j j ≃ GridNodeIndex I t false j j ⊕ Unit) :
    ∀ j : ℕ, GridNodeIndex I t false j j ⊕ Unit ≃ GridNodeIndex I t true j j
  | 0 => Equiv.refl (GridNodeIndex I t false 0 0 ⊕ Unit)
  | j + 1 => (matching (j + 1)).symm

end DiscreteSeries
