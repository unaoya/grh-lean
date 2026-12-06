module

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

/-- The point datum at a reference matrix, pulled back along the ring homomorphism `ρ`. -/
def reducedPointDatum {R R' m n : Type*} [CommRing R] [CommRing R'] [DecidableEq R']
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : R →+* R') (p : Matrix m n R') (x : Matrix m n R) : ℂ :=
  (show Matrix m n R' → ℂ from Pi.single p 1) (x.map ρ)

variable {R R' : Type*} [CommRing R] [CommRing R'] [DecidableEq R']
  {ι : GridNode → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]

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

/-- If the point datum at the reduction of a matrix with a left inverse is nonzero, the given
matrix has a left inverse whenever reduction is a local ring homomorphism. -/
lemma hasLeftInv_of_reducedPointDatum_ne_zero {R R' m n : Type*}
    [CommRing R] [CommRing R'] [DecidableEq R']
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : R →+* R') [IsLocalHom ρ] {p x : Matrix m n R} (hp : HasLeftInv p)
    (hx : reducedPointDatum ρ (p.map ρ) x ≠ 0) : HasLeftInv x := by
  obtain ⟨L, hL⟩ := hp
  have h_reduction : x.map ρ = p.map ρ := Pi.support_single_subset hx
  have h_map : (L * x).map ρ = 1 := by
    rw [Matrix.map_mul, h_reduction, ← Matrix.map_mul, hL]
    exact Matrix.map_one _ ρ.map_zero ρ.map_one
  have h_unit : IsUnit (L * x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit ρ
    rw [ρ.map_det, RingHom.mapMatrix_apply, h_map, Matrix.det_one]
    exact isUnit_one
  exact ⟨_ * L, (Matrix.mul_assoc ..).trans h_unit.val_inv_mul⟩

/-- The point datum of the first path is the product of the point data of its two columns.
Each column may reduce to its own residue ring. With the standard inclusions, this is the
former `AdmissibleData.firstPointDatum`. -/
def firstPointDatum {A : Bool → Type*} [∀ z, CommRing (A z)] [∀ z, DecidableEq (A z)]
    (ρ : ∀ z : Bool, R →+* A z) (m : ℕ)
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (A z))
    (S : GridEdgeTuple R ι) : ℂ :=
  columnPointDatum (ρ false) false 0 0 m (reference false) S *
    columnPointDatum (ρ true) true 0 0 m (reference true) S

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
