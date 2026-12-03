module

public import Foundations.LinearAlgebra.General.MatrixMinors.GramDeterminant

/-!
# Determinant of the compression to the range of a linear map

For a finite-dimensional complex inner product space, the determinant on the range
of an injective map can be computed from its adjoint and its Gram determinant.

## Relation to the literature

Source: undetermined. The identities use the orthogonal projection onto the range
and invariance of the determinant under conjugation.
-/

@[expose] public section

namespace MatrixAlgebra

open Function Module LinearMap InnerProductSpace IsAlgClosed

/-- Restrict `T` to the range of `u` and project its values orthogonally back to that range. -/
noncomputable def compressToRange {U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : U →ₗ[ℂ] V) (T : End ℂ V) : End ℂ u.range :=
  u.range.orthogonalProjectionOnto.toLinearMap ∘ₗ T.domRestrict u.range

/-- Let `u : U → V` be an injective linear map of finite-dimensional complex inner product spaces,
`pr` the orthogonal projection of `V` to the range of `u`, and `T` an operator on `V`. The
determinant of `pr T` on the range of `u`, times `u.normDet ^ 2 = det (u* u)`, is `det (u* T u)`. -/
lemma normDet_sq_mul_det_compression {U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (T : End ℂ V) {u : U →ₗ[ℂ] V} (hu : Injective u) :
    u.normDet ^ 2 * (compressToRange u T).det =
      (u.adjoint ∘ₗ T ∘ₗ u).det := by
  -- `u*` kills the orthogonal complement of the range, so `u* u (u⁻¹ pr T u) = u* T u`.
  let e : U ≃ₗ[ℂ] u.range := .ofInjective u hu
  let S := compressToRange u T
  have h_apply (z : u.range) : u (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  have h_comp : u.adjoint ∘ₗ T ∘ₗ u =
      (u.adjoint ∘ₗ u) ∘ₗ (e.symm.toLinearMap ∘ₗ S ∘ₗ e.symm.symm.toLinearMap) := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    have h_proj : inner ℂ (u x) (u.range.starProjection (T (u y))) = inner ℂ (u x) (T (u y)) :=
      u.range.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u x, x, rfl⟩ (T (u y))
    simpa [adjoint_inner_right, h_apply, S, e, compressToRange] using h_proj.symm
  rw [h_comp, det_comp, LinearMap.det_conj, ← normDet_sq, RCLike.ofReal_pow]
  rfl

/-- If the inner products induced by `T` on the image of `u` are `ρ` times those induced by
`A` on the source, the Gram determinant of `u` times the determinant of the compression
is `det A * ρ ^ finrank ℂ U`. -/
lemma normDet_sq_mul_det_compression_of_inner_eq_smul {U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : U →ₗ[ℂ] V) (hu : Injective u) (T : End ℂ V) (A : End ℂ U) (ρ : ℂ)
    (h_inner : ∀ x y, inner ℂ (u x) (T (u y)) = ρ * inner ℂ x (A y)) :
    u.normDet ^ 2 * (compressToRange u T).det = A.det * ρ ^ finrank ℂ U := by
  have h_comp : u.adjoint ∘ₗ T ∘ₗ u = ρ • A := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right, ← h_inner]
    exact u.adjoint_inner_right x (T (u y))
  rw [normDet_sq_mul_det_compression T hu, h_comp, LinearMap.det_smul]
  exact mul_comm _ _

/-- If every eigenvalue `α` of `u` satisfies `‖f α‖ ≤ B`, then `‖f u.det‖ ≤ B ^ finrank ℂ L`.
The determinant is the product of the roots of the characteristic polynomial, with multiplicity. -/
lemma norm_map_det_le_pow {K L : Type} [NormedField K] [AddCommGroup L] [Module ℂ L]
    [Module.Finite ℂ L] (f : ℂ →+* K) (u : End ℂ L) {B : ℝ}
    (h_eigen : ∀ (α : ℂ) (z : L), u.HasEigenvector α z → ‖f α‖ ≤ B) :
    ‖f u.det‖ ≤ B ^ finrank ℂ L := by
  let N : ℂ →* ℝ := (normHom (α := K)).toMonoidHom.comp f.toMonoidHom
  have h : N u.det ≤ B ^ finrank ℂ L := by
    rw [End.det_eq_prod_roots_charpoly_of_splits (splits _), map_multiset_prod,
      ← u.charpoly_natDegree, ← card_roots_eq_natDegree]
    refine Multiset.prod_map_le_pow_card (fun α _ ↦ norm_nonneg (f α)) fun α hα ↦ ?_
    obtain ⟨z, hz⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly u α).2
      (Polynomial.isRoot_of_mem_roots hα)).exists_hasEigenvector
    exact h_eigen α z hz
  exact h

/-- When the pullback pairing for `T` is `ρ` times the pairing for `A`, multiplying the
normalized reciprocal by the Gram determinant of `u` replaces the two factors `R`
and `ρ` with their product `K`. -/
lemma det_compressToRange_mul_pow_mul_normDet_sq {U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : U →ₗ[ℂ] V) (hu : Injective u) (T : End ℂ V) (A : End ℂ U) {ρ R K : ℂ}
    (h_inner : ∀ x y, inner ℂ (u x) (T (u y)) = ρ * inner ℂ x (A y))
    (h_reciprocal : R * ρ = K) :
    ((compressToRange u T).det * R ^ finrank ℂ U) * (u.normDet : ℂ) ^ 2 =
      A.det * K ^ finrank ℂ U := by
  calc
    _ = ((u.normDet : ℂ) ^ 2 * (compressToRange u T).det) * R ^ finrank ℂ U := by ac_rfl
    _ = _ := by
      rw [normDet_sq_mul_det_compression_of_inner_eq_smul u hu T A ρ h_inner,
        mul_assoc, ← mul_pow, mul_comm ρ R, h_reciprocal]

/-- At any normed-field embedding, the logarithmic costs of the compressed determinant
and the Hecke reciprocal add, with the latter taken once per source dimension. -/
lemma norm_map_det_compressToRange_mul_pow_le {U V K F : Type} [NormedField K]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    [FunLike F ℂ K] [RingHomClass F ℂ K] (σ : F) (u : U →ₗ[ℂ] V) (T : End ℂ V) (R : ℂ) {a b : ℝ}
    (h_det : ‖σ (compressToRange u T).det‖ ≤ Real.exp (finrank ℂ U * a))
    (h_reciprocal : ‖σ R‖ ≤ Real.exp b) :
    ‖σ ((compressToRange u T).det * R ^ finrank ℂ U)‖ ≤ Real.exp (finrank ℂ U * (a + b)) := by
  rw [map_mul, norm_mul, map_pow, norm_pow]
  calc
    _ ≤ Real.exp (finrank ℂ U * a) * Real.exp b ^ finrank ℂ U := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, mul_add]

end MatrixAlgebra
