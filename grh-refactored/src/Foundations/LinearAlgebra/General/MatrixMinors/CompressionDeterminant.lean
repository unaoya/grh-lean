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

open Function Module LinearMap InnerProductSpace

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

/-- If the diagonal pairing of `T` on the image of an injective map never vanishes on a
nonzero vector, the determinant of its compression to that image is nonzero. -/
lemma det_compressToRange_ne_zero_of_inner_ne_zero
    {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : U →ₗ[ℂ] V) (hu : Injective u) (T : End ℂ V)
    (h_inner : ∀ y : U, y ≠ 0 → inner ℂ (u y) (T (u y)) ≠ 0) :
    (compressToRange u T).det ≠ 0 := by
  let A := u.adjoint ∘ₗ T ∘ₗ u
  have h_ker : ker A = ⊥ := by
    refine ker_eq_bot'.2 fun y hy ↦ by_contra fun hy_ne ↦ ?_
    have h_pairing : inner ℂ y (A y) = inner ℂ (u y) (T (u y)) :=
      u.adjoint_inner_right y (T (u y))
    exact h_inner y hy_ne (by rw [← h_pairing, hy, inner_zero_right])
  have h_det : A.det ≠ 0 := fun h_zero ↦ (det_eq_zero_iff_ker_ne_bot.1 h_zero) h_ker
  exact right_ne_zero_of_mul ((normDet_sq_mul_det_compression T hu).trans_ne h_det)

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

/-- If the characteristic polynomial of `u` splits and every eigenvalue `α` satisfies
`‖f α‖ ≤ B`, then `‖f u.det‖ ≤ B ^ finrank F L`. The determinant is the product of the roots
of the characteristic polynomial, with multiplicity. -/
lemma norm_map_det_le_pow {F K L : Type*} [Field F] [NormedField K] [AddCommGroup L]
    [Module F L] [Module.Finite F L] (f : F →+* K) (u : End F L) (h_split : u.charpoly.Splits)
    {B : ℝ} (h_eigen : ∀ α, u.HasEigenvalue α → ‖f α‖ ≤ B) :
    ‖f u.det‖ ≤ B ^ finrank F L := by
  let N : F →* ℝ := (normHom (α := K)).toMonoidHom.comp f.toMonoidHom
  have h : N u.det ≤ B ^ finrank F L := by
    rw [End.det_eq_prod_roots_charpoly_of_splits h_split, map_multiset_prod,
      ← u.charpoly_natDegree, h_split.natDegree_eq_card_roots]
    refine Multiset.prod_map_le_pow_card (fun α _ ↦ norm_nonneg (f α)) fun α hα ↦ ?_
    exact h_eigen α ((End.hasEigenvalue_iff_isRoot_charpoly u α).2 (Polynomial.isRoot_of_mem_roots hα))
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
