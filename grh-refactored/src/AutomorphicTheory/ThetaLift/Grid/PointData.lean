module

public import AutomorphicTheory.ThetaLift.Weil.ReducedPointMatrices
public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices

/-!
# Point data under residue reduction

A finite matrix has point datum one if it reduces to the selected matrix, and zero otherwise.

## Relation to the literature
Source: known.
-/

open Finset Matrix MatrixAlgebra

@[expose] public section


namespace ThetaLift


variable {R R' : Type*} [CommRing R] [CommRing R'] [DecidableEq R']
  {ι : GridNode → Type*} [∀ p, Fintype (ι p)]

/-- The indicator that every matrix in the column from `(a, b)` to `(a, m)` reduces to its
specified reference matrix. For the first column with standard inclusions, this specializes to
the former `AdmissibleData.columnPointDatum`. -/
def columnPointDatum (ρ : R →+* R') (z : Bool) (a b m : ℕ)
    (reference : ∀ i, Matrix (ι (z, a, i + 1)) (ι (z, a, i)) R')
    (S : GridEdgeTuple R ι) : ℂ :=
  ∏ i ∈ Ico b m, reducedPointDatum ρ (reference i) (S (columnEdge z a i))

/-- A column point datum depends only on the tuple entries along the specified column. -/
lemma columnPointDatum_congr {ρ : R →+* R'} {z : Bool} {a b m : ℕ}
    {reference : ∀ i, Matrix (ι (z, a, i + 1)) (ι (z, a, i)) R'}
    {S S' : GridEdgeTuple R ι} (hS : ∀ i ∈ Ico b m, S (columnEdge z a i) = S' (columnEdge z a i)) :
    columnPointDatum ρ z a b m reference S = columnPointDatum ρ z a b m reference S' :=
  prod_congr rfl fun i hi ↦ by rw [hS i hi]

/-- If the datum along the column is nonzero, each factor is one. -/
lemma columnPointDatum_eq_one_of_ne_zero {ρ : R →+* R'} {z : Bool} {a b m : ℕ}
    {reference : ∀ i, Matrix (ι (z, a, i + 1)) (ι (z, a, i)) R'}
    {S : GridEdgeTuple R ι} (h : columnPointDatum ρ z a b m reference S ≠ 0) :
    columnPointDatum ρ z a b m reference S = 1 := by
  refine prod_eq_one fun i hi ↦ ?_
  have h_factor := prod_ne_zero_iff.1 h i hi
  have h_reduction : (S (columnEdge z a i)).map ρ = reference i :=
    Pi.support_single_subset h_factor
  simp [reducedPointDatum, h_reduction]


/-- The point datum of the first path is the product of the point data of its two columns.
Each column may reduce to its own residue ring. With the standard inclusions, this is the
former `AdmissibleData.firstPointDatum`. -/
def firstPointDatum {A : Bool → Type*} [∀ z, CommRing (A z)] [∀ z, DecidableEq (A z)]
    (ρ : ∀ z : Bool, R →+* A z) (m : ℕ)
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (A z))
    (S : GridEdgeTuple R ι) : ℂ :=
  columnPointDatum (ρ false) false 0 0 m (reference false) S *
    columnPointDatum (ρ true) true 0 0 m (reference true) S

variable [∀ p, DecidableEq (ι p)]

/-- The first path point datum is fixed by a tuple action whose node matrices reduce to the identity
and whose product of edge characters is one. -/
lemma firstPointDatum_gridTupleAction {A : Bool → Type*}
    [∀ z, CommRing (A z)] [∀ z, DecidableEq (A z)]
    (ρ : ∀ z : Bool, R →+* A z) (m : ℕ)
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (A z))
    (χ : GridNode × GridNode → MulChar R ℂ) (g : GridNodeFamily R ι)
    (h_node : ∀ z : Bool, ∀ i ≤ m, (g (z, 0, i)).map (ρ z) = 1)
    (h_char : gridEdgeCharProd χ g (TwoGridPath.first m).edges = 1)
    (S : GridEdgeTuple R ι) :
    gridEdgeCharProd χ g (TwoGridPath.first m).edges *
      firstPointDatum ρ m reference (gridTupleAction g S) = firstPointDatum ρ m reference S := by
  have h_column (z : Bool) :
      columnPointDatum (ρ z) z 0 0 m (reference z) (gridTupleAction g S) =
        columnPointDatum (ρ z) z 0 0 m (reference z) S := by
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' : i < m := (mem_Ico.1 hi).2
    simp [reducedPointDatum, gridTupleAction, Matrix.map_mul, -coe_units_inv,
      ← GeneralLinearGroup.val_map_apply, h_node z i hi'.le, h_node z (i + 1) hi']
  simp [h_char, firstPointDatum, h_column]

end ThetaLift

end
