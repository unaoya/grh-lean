module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.MulChar.Lemmas
public import AutomorphicTheory.ThetaLift.Grid.Paths

/-!
# Matrices and determinant characters on the edges of the grids

A tuple attaches a matrix to each ordered pair of nodes. Independent changes of basis at the
nodes act on the tuples, and the edge characters give a multiplicative factor for that action.

## Relation to the literature
Source: known.
-/

open Finset Matrix

@[expose] public section



namespace ThetaLift

/-- Matrices from the source index to the target index at every ordered pair of nodes. -/
abbrev GridEdgeTuple (R : Type*) (ι : GridNode → Type*) : Type _ :=
  ∀ e : GridNode × GridNode, Matrix (ι e.2) (ι e.1) R

/-- A family of invertible matrices, one at each node. -/
abbrev GridNodeFamily (R : Type*) [CommRing R] (ι : GridNode → Type*)
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] : Type _ :=
  ∀ v : GridNode, GL (ι v) R

variable {R : Type*} [CommRing R] {ι : GridNode → Type*}
  [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- Change the bases at both ends of each edge by the family `g`. -/
def gridTupleAction (g : GridNodeFamily R ι) (S : GridEdgeTuple R ι) : GridEdgeTuple R ι :=
  fun e ↦ ((g e.2)⁻¹).val * S e * (g e.1).val

/-- The changes of bases act on edge tuples on the right. -/
lemma gridTupleAction_mul (g g' : GridNodeFamily R ι) (S : GridEdgeTuple R ι) :
    gridTupleAction (g * g') S = gridTupleAction g' (gridTupleAction g S) := by
  funext e
  simp [gridTupleAction, Matrix.mul_assoc]

lemma gridTupleAction_one (S : GridEdgeTuple R ι) : gridTupleAction 1 S = S := by
  funext e
  simp [gridTupleAction]

/-- The product over the designated edges of their characters on the quotient of the target and
source determinants. -/
noncomputable def gridEdgeCharProd (χ : GridNode × GridNode → MulChar R ℂ) (g : GridNodeFamily R ι)
    (w : Finset (GridNode × GridNode)) : ℂ :=
  ∏ e ∈ w, (χ e).toUnitHom ((g e.2).det / (g e.1).det)

/-- The product of edge characters is multiplicative in the changes of bases. -/
lemma gridEdgeCharProd_mul (χ : GridNode × GridNode → MulChar R ℂ) (g g' : GridNodeFamily R ι)
    (w : Finset (GridNode × GridNode)) :
    gridEdgeCharProd χ (g * g') w = gridEdgeCharProd χ g w * gridEdgeCharProd χ g' w := by
  simp [gridEdgeCharProd, prod_mul_distrib, field]

/-- For a finite coefficient ring the character product is a root of unity. -/
lemma isOfFinOrder_gridEdgeCharProd [Finite R] (χ : GridNode × GridNode → MulChar R ℂ)
    (g : GridNodeFamily R ι) (w : Finset (GridNode × GridNode)) :
    IsOfFinOrder (gridEdgeCharProd χ g w) :=
  (CommMonoid.torsion ℂ).prod_mem fun e _ ↦
    show IsOfFinOrder (((χ e).toUnitHom ((g e.2).det / (g e.1).det) : ℂˣ) : ℂ) from
      (χ e).isOfFinOrder (Units.isUnit _).isOfFinOrder

end ThetaLift

end
