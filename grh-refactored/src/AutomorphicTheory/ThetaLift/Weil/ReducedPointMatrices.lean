module

public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices

/-!
# Point matrices under residue reduction

For a ring homomorphism `ρ : R →+* R'`, `reducedPointDatum ρ p x` is the point
indicator at `p` evaluated at `x.map ρ`. If `ρ` is local and `p` over `R` admits
a left inverse, a nonzero indicator at `p.map ρ` implies that `x` also has one.

## Relation to the literature

Source: undetermined.
-/

open Finset Matrix MatrixAlgebra

@[expose] public section

noncomputable section

namespace ThetaLift

/-- Evaluate the point indicator `Pi.single p 1` at `x.map ρ`. -/
def reducedPointDatum {R R' m n : Type*} [CommRing R] [CommRing R'] [DecidableEq R']
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : R →+* R') (p : Matrix m n R') (x : Matrix m n R) : ℂ :=
  (show Matrix m n R' → ℂ from Pi.single p 1) (x.map ρ)

/-- For local `ρ`, if `p` has a left inverse and `reducedPointDatum ρ (p.map ρ) x ≠ 0`,
then `x` has a left inverse. -/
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
