module

public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices

/-!
# Point matrices under residue reduction

A point indicator under reduction and preservation of left invertibility under a local map.

## Relation to the literature

Source: undetermined.
-/

open Finset Matrix MatrixAlgebra

@[expose] public section

noncomputable section

namespace ThetaLift

/-- The point datum at a reference matrix, pulled back along the ring homomorphism `ρ`. -/
def reducedPointDatum {R R' m n : Type*} [CommRing R] [CommRing R'] [DecidableEq R']
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : R →+* R') (p : Matrix m n R') (x : Matrix m n R) : ℂ :=
  (show Matrix m n R' → ℂ from Pi.single p 1) (x.map ρ)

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

end ThetaLift

end
