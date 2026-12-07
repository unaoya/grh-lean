module

public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Row stabilizers and determinants of selected columns

The row stabilizer fixes the rows of a matrix under right multiplication after
applying a ring homomorphism, and fixes the identity columns outside an embedding.
A multiplicative character evaluated on the selected minor gives a function whose
product with a row-invariant function can be evaluated on the stabilizer.

## Relation to the literature

Source: undetermined. The results concern the row stabilizer and the determinant of the selected minor.
-/

open MatrixAlgebra

@[expose] public section

noncomputable section

/-!
## The function χ(det z) F(z⁻¹ y) on a row stabilizer as a product

`MatrixAlgebra.inclMatrix R e` is the N × r matrix whose column j is the unit vector e j.
-/

section RowStabilizer

open Matrix MulAction

namespace Exchange

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [DecidableEq r] [Fintype N]
  [DecidableEq N]

/-- Write `P = 1 - inclMatrix R e * (inclMatrix R e)ᵀ`. The condition `z * P = P` fixes the
columns of the identity outside the image of `e`. -/
abbrev FixesColsOff (e : r ↪ N) (z : Matrix N N R) : Prop :=
  z * (1 - inclMatrix R e * (inclMatrix R e)ᵀ) = 1 - inclMatrix R e * (inclMatrix R e)ᵀ

omit [DecidableEq r] in
/-- A matrix fixing the columns outside `e` is the identity plus the difference on the
columns indexed by `e`, put back in those columns. -/
lemma FixesColsOff.eq_one_add_mul_inclMatrix_transpose {e : r ↪ N} {z : Matrix N N R}
    (hz : FixesColsOff e z) : z = 1 + ((z - 1) * inclMatrix R e) * (inclMatrix R e)ᵀ := by
  linear_combination (norm := noncomm_ring [Matrix.mul_assoc]) hz

omit [DecidableEq r] [Fintype N] in
open scoped Classical in
private lemma submatrix_id_one_add_mul_inclMatrix_transpose [Finite N] (e : r ↪ N) (u : Matrix N r R) :
    (1 + u * (inclMatrix R e)ᵀ).submatrix id e = inclMatrix R e + u := by
  let : Fintype N := Fintype.ofFinite N
  simp [← mul_inclMatrix, Matrix.add_mul, Matrix.mul_assoc, inclMatrix_transpose_mul_self]

/-- The determinant of a matrix fixing the columns outside `e` is the determinant of the
square minor on the rows and columns indexed by `e`. -/
lemma FixesColsOff.det_submatrix_eq {e : r ↪ N} {z : Matrix N N R} (hz : FixesColsOff e z) :
    (z.submatrix e e).det = z.det := by
  change ((z.submatrix id e).submatrix e id).det = z.det
  rw [hz.eq_one_add_mul_inclMatrix_transpose, submatrix_id_one_add_mul_inclMatrix_transpose,
    ← inclMatrix_transpose_mul, Matrix.mul_add, inclMatrix_transpose_mul_self, det_one_add_mul_comm]

omit [DecidableEq r] in
open scoped Classical in
/-- On a matrix fixing the columns outside `e`, checking that `w` is fixed after applying
`φ` reduces to checking the columns indexed by `e`. -/
lemma FixesColsOff.mul_map_submatrix_eq_iff {e : r ↪ N} {z : Matrix N N R}
    (hz : FixesColsOff e z) (φ : R →+* S) (w : Matrix c N S) :
    w * (z.submatrix id e).map φ = w * inclMatrix S e ↔ w * z.map φ = w := by
  let u := (z - 1) * inclMatrix R e
  have h_eq : z = 1 + u * (inclMatrix R e)ᵀ := hz.eq_one_add_mul_inclMatrix_transpose
  rw [h_eq, submatrix_id_one_add_mul_inclMatrix_transpose]
  -- Both equations express `w * u.map φ = 0`.
  have h_w_all : w * (1 + u * (inclMatrix R e)ᵀ).map φ = w ↔ w * u.map φ = 0 := by
    simp [Matrix.map_add, map_inclMatrix, Matrix.mul_add, transpose_map, ← w.mul_assoc,
      (mul_left_injective_of_inv _ _ (inclMatrix_transpose_mul_self e)).eq_iff'
        (Matrix.zero_mul _)]
  rw [h_w_all]
  simp [Matrix.map_add, map_inclMatrix, Matrix.mul_add]

/-- The row stabilizer consists of `A` satisfying both `A * P = P` and `w * A.map φ = w`.
Here `P = 1 - inclMatrix R e * (inclMatrix R e)ᵀ` projects off the columns indexed by `e`. The action
on `P` is by left multiplication and the action on `w` is by right multiplication. -/
def rowStabilizer (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N) : Subgroup (GL N R) :=
  -- the set is the intersection of two stabilizers, for left and for right multiplication
  Subgroup.copy (s := {A : GL N R | FixesColsOff e A.1 ∧ w * A.1.map φ = w})
    (stabilizer (GL N R) (1 - inclMatrix R e * (inclMatrix R e)ᵀ) ⊓
      ((stabilizer (Matrix N N S)ᵐᵒᵖˣ w.row).comap Units.opEquiv.symm.toMonoidHom).unop.comap
        (GeneralLinearGroup.map φ))
    rfl

open scoped Classical in
/-- The function of an N×r matrix σ equal to χ(det of the rows e of σ) if
`w * σ.map φ = w * inclMatrix S e`, and 0 otherwise. -/
def columnDatum (χ : MulChar R ℂ) (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N)
    (σ : Matrix N r R) : ℂ :=
  if w * map σ φ = w * inclMatrix S e then χ (submatrix σ e id).det else 0

open scoped Classical in
/-- Let H = `rowStabilizer φ w e` be the group of the invertible A that have the columns of 1 off
the image of e and satisfy w · φ(A) = w, let F be left invariant under H, and let z be an N × N
matrix. Then `columnDatum` of the columns e of z, times F(y) if z has the columns of 1 off e and 0
otherwise, equals χ(det z) F(z⁻¹ y) if z lies in H, and 0 otherwise. -/
lemma columnDatum_mul_ite_eq_ite_mem_rowStabilizer (χ : MulChar R ℂ) (φ : R →+* S)
    (w : Matrix c N S) (e : r ↪ N) {F : Matrix N a R → ℂ}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix N a R, F (A.val * y) = F y) (y : Matrix N a R)
    (z : Matrix N N R) :
    columnDatum χ φ w e (z.submatrix id e) * (if FixesColsOff e z then F y else 0) =
      if ∃ Z ∈ rowStabilizer φ w e, Z.val = z then χ z.det * F (z⁻¹ * y) else 0 := by
  -- On a matrix with the columns of `1` off `e`, the datum `columnDatum` can be read on the whole
  -- matrix.
  have h_datum (hz : FixesColsOff e z) :
      columnDatum χ φ w e (z.submatrix id e) = if w * z.map φ = w then χ z.det else 0 := by
    rw [columnDatum, hz.mul_map_submatrix_eq_iff φ w]
    change (if w * z.map φ = w then χ (z.submatrix e e).det else 0) = _
    rw [hz.det_submatrix_eq]
  have h_mem (Z : GL N R) :
      Z ∈ rowStabilizer φ w e ↔ FixesColsOff e Z.1 ∧ w * Z.1.map φ = w := .rfl
  split_ifs with h_fixes hz hz
  · obtain ⟨Z, hZ, rfl⟩ := hz
    have hF_inv : F (Z.val⁻¹ * y) = F y := by simpa [coe_units_inv] using hF Z⁻¹ (inv_mem hZ) y
    rw [h_datum h_fixes, ite_eq_left ((h_mem Z).1 hZ).right, hF_inv]
  · -- If `z` satisfies both conditions without being in the group, it is not invertible.
    have h_det (h_rows : w * z.map φ = w) : χ z.det = 0 := χ.map_nonunit fun h_unit ↦ by
      obtain ⟨Z, rfl⟩ := (isUnit_iff_isUnit_det z).2 h_unit
      exact hz ⟨Z, (h_mem Z).2 ⟨h_fixes, h_rows⟩, rfl⟩
    simp +contextual [h_datum h_fixes, h_det]
  · obtain ⟨Z, hZ, rfl⟩ := hz
    exact absurd ((h_mem Z).1 hZ).left h_fixes
  · exact mul_zero _

end Exchange

end RowStabilizer
