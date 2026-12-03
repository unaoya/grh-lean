module

public import NumberTheory.ProductFormula.CoordinateMinors
public import Foundations.LinearAlgebra.Colength

/-!
# Coordinate colengths of lattices

An integral coordinate map has colength norm one on submodules of its coordinate lattice.
Colength certificates give a bound even when there are nonintegral coordinates.

## Relation to the literature

Source: new.
-/

open MatrixAlgebra NumberFields

@[expose] public section

open scoped NNReal ENNReal

namespace ProductFormula

open Matrix Submodule

/-- If `ColengthDvd M (coordinateLattice ι c) (p ^ l)` with `p = ι.prime`, then
`colengthNorm ι c M ≤ ENNReal.ofReal (p ^ l)`. For each finite family, the certificate
combines the rows into the coordinate lattice with a determinant dividing `p ^ l`. -/
lemma colengthNorm_le_of_colengthDvd {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J]
    (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ) (M : Submodule ι.integers V) (l : ℕ)
    (h : ColengthDvd M (coordinateLattice ι c) ((ι.prime : ℕ) ^ l)) :
    colengthNorm ι c M ≤ ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ l) := by
  refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
  obtain ⟨u, hu_det, hu⟩ := h n (fun i ↦ (x i : V)) fun i ↦ (x i).prop
  let U : Matrix (Fin n) (Fin n) ℂ := u.map ι.integers.subtype
  have h_mat : maximalMinorNorm ι.iso.toRingHom (U * coordinateMatrix c (fun i ↦ (x i : V))) ≤ 1 := by
    rw [← coordinateMatrix_sum_smul]
    exact maximalMinorNorm_le_one ι.iso.toRingHom fun i j ↦
      (coordinateLattice_mem_iff ι c _).1 (hu i) j
  rw [maximalMinorNorm_mul_left] at h_mat
  have h_det_eq : U.det = (u.det : ℂ) := (ι.integers.subtype.map_det u).symm
  have h_det : ((((ι.prime : ℕ) : ℝ) ^ l)⁻¹) ≤ ‖ι.iso U.det‖ := by
    rw [h_det_eq]
    exact ι.inv_pow_le_norm_of_dvd hu_det
  have h_prod : ‖ι.iso U.det‖ *
      (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ) ≤ 1 := by
    exact_mod_cast h_mat
  have h_pos : 0 < ((ι.prime : ℕ) : ℝ) ^ l :=
    pow_pos (by exact_mod_cast ι.prime.prop.pos) _
  have h_scaled : (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ) /
      (((ι.prime : ℕ) : ℝ) ^ l) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right h_det (by positivity)).trans h_prod
  have h_norm : (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^ l := by
    simpa only [one_mul] using (div_le_iff₀ h_pos).1 h_scaled
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h_norm

/-- The coordinate lattice of a composite is the linear preimage of the coordinate lattice. -/
lemma coordinateLattice_comp {V W : Type} {J : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (f : W →ₗ[ℂ] V) :
    coordinateLattice ι (c.comp f) = (coordinateLattice ι c).comap (f.restrictScalars ι.integers) := by
  ext x
  simp only [coordinateLattice_mem_iff, mem_comap, LinearMap.restrictScalars_apply, LinearMap.comp_apply]

/-- On a submodule that the map carries into `M`, pulled-back coordinates have colength
norm at most that of `M`. -/
lemma colengthNorm_comp_le {V W : Type} {J : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype J] (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (f : W →ₗ[ℂ] V) (M : Submodule ι.integers V) (N : Submodule ι.integers W)
    (hf : ∀ x ∈ N, f x ∈ M) :
    colengthNorm ι (c.comp f) N ≤ colengthNorm ι c M := by
  refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
  exact le_iSup_of_le n (le_iSup_of_le (fun i ↦ (⟨f (x i), hf (x i) (x i).prop⟩ : M)) le_rfl)

/-- Every family in the coordinate lattice has all its entries integral.
The empty family attains the resulting colength norm of one. -/
lemma colengthNorm_eq_one_of_le_coordinateLattice {V J : Type}
    [AddCommGroup V] [Module ℂ V] [Fintype J]
    (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ) (M : Submodule ι.integers V)
    (hM : M ≤ coordinateLattice ι c) : colengthNorm ι c M = 1 := by
  refine le_antisymm ?_ (one_le_colengthNorm ι c M)
  refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
  rw [← ENNReal.coe_one]
  exact ENNReal.coe_le_coe.2 (maximalMinorNorm_le_one ι.iso.toRingHom fun i j ↦
    (coordinateLattice_mem_iff ι c _).1 (hM (x i).prop) j)

end ProductFormula
