module

public import KeyTheorems.PoincareMap.Terms.Cells.FrameMinorGauges

/-!
# The bordered minor of the frame products

Hermitian products with a moved frame give a relation on the first
rows of the frame product matrix. The determinant after a row
replacement yields the norm of the bordered minor.

## Relation to the literature

Source: new. Part of the description of the terms of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

/-!
## The hermitian form against a moved frame

Let `k` be an isometry and `n` a vector orthogonal to `f` and `k f`.
`PoincareMap.BesselSeriesData.isotropicRows_conjTranspose_mul_eq` expresses the conjugate transpose of the first `ϱ`
rows of the frame Gram matrix of `k`, applied to the `e`-coordinates of `n`, through the form `T` on
the middle parts.
-/

section FrameForm

open Matrix

/-- Let `T` be a Gram matrix on the middle coordinates and `k` an isometry of `T.splitGram`, the
form made of `ϱ` hyperbolic pairs `e_a`, `e*_a` around `T`. Let the columns of `n` be orthogonal to
both frames `f` and `k f`: to `A` and `k A`, and to `z` and `k z`. Then the adjoint of the first `ϱ`
rows of the matrix `T.frameGram k` of products of `f` with `k f`, times minus the `e_a`-coordinates
`n.toRows₁` of `n`, is the matrix of `T`-products of the middle coordinates `movedFrameMiddleCoords k` of `k f`
with the middle coordinates `n.toRows₂.toRows₁` of `n`. -/
lemma PoincareMap.BesselSeriesData.isotropicRows_conjTranspose_mul_eq {R σ : Type*} [CommRing R] [StarRing R]
    {𝔰 : Shape} {T : 𝔰.Form R} {k : T.G} {n : Matrix 𝔰.BesselIndex σ R}
    (h_isotropic : (isotropicFramePair k)ᴴ * T.splitGram * n = 0)
    (h_z : zRowBlockDiagonal T * linkMatrix k * n = 0) :
    (isotropicRows (T.frameGram k))ᴴ * -n.toRows₁ =
      (movedFrameMiddleCoords k.val.val)ᴴ * T * n.toRows₂.toRows₁ := by
  rw [← framePair_last_eq_zRowBlockDiagonal_mul] at h_z
  ext l i
  -- The products with the `e_a` are the `e*`-coordinates of the column `i`, which therefore vanish.
  have h_eStar (a : Fin 𝔰.ϱ) : n (Sum.inr (Sum.inr a)) i = 0 := by
    simpa [mul_apply, splitGram, Matrix.one_apply, apply_ite star] using
      congrFun (congrFun h_isotropic (Sum.inl a)) i
  -- The entry is the product of the column `i` with the vector of index `l` of `k f`.
  have h_frame : ((framePair k)ᴴ * T.splitGram * n) (Sum.inr l) i = 0 := by
    induction l using Fin.lastCases with
    | last => exact congrFun (congrFun h_z (Sum.inr ())) i
    | cast a => exact congrFun (congrFun h_isotropic (Sum.inr a)) i
  simpa [mul_apply, splitGram, frameGram, h_eStar, neg_eq_iff_add_eq_zero,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.one_apply,
    fromBlocks_conjTranspose] using h_frame

end FrameForm

/-!
## The padded matrix with the last row of the products

For `γ` of cell rank `j`, keep the first `j` rows and the last row of the matrix of products, and
complete them by rows of the identity matrix. The determinant is the minor `S.leadingAndLastMinor j γ`,
and its norm is `normalizedLeadingMinorNorm j γ` times a power of `N`. This expresses the gauges through `normalizedLeadingMinorNorm`.
-/

section LastRow

open Matrix Fin

/-- If `B y` is the `i`-th basis vector, then putting `r` for the `i`-th row of `B` multiplies the
determinant by `r ⬝ᵥ y`. -/
lemma PoincareMap.det_updateRow_of_mulVec_eq_single {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {B : Matrix n n R} {i : n} {y : n → R} (hy : B *ᵥ y = Pi.single i 1) (r : n → R) :
    (B.updateRow i r).det = r ⬝ᵥ y * B.det := by
  have h_col : B.adjugate *ᵥ Pi.single i 1 = B.det • y := by
    rw [← hy, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  calc (B.updateRow i r).det = (r ᵥ* B.adjugate) ⬝ᵥ Pi.single i 1 := by
        rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
          mulVec_transpose, dotProduct_single, mul_one]
    _ = r ⬝ᵥ y * B.det := by
        rw [← dotProduct_mulVec, h_col, dotProduct_smul, smul_eq_mul, mul_comm]

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-- The leading minors for `γ⁻¹` are the conjugates of those for `γ`, so their norms agree. -/
lemma normalizedLeadingMinorNorm_inv {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} :
    S.normalizedLeadingMinorNorm j γ⁻¹ = S.normalizedLeadingMinorNorm j γ := by
  simp [normalizedLeadingMinorNorm, leadingMinor, ← conjTranspose_submatrix, abs_norm_eq_prod_norm_sq]

/-- Let the CM field `E` have `r = numInfPlaces E` infinite places and contain a primitive `5040`-th
root of unity. Let `N = S.N` be the prime of the data `S`. Let `γ` have cell rank `j`
(`S.HasCellRank j γ`); in particular the leading minor of order `j` of `Z` is nonzero. Here
`Z = S.frameProducts γ` is the matrix of hermitian products of the frame `f = (e₁,…,e_ϱ,z)` with
`γ f`. Keep the rows `a < j` and the last row (index `𝔰.top`) of `Z`, and put rows of the identity
matrix for the others. The absolute value of the norm to `ℚ` of the determinant is
`N ^ (2 r) * S.normalizedLeadingMinorNorm j γ`. -/
lemma HasCellRank.abs_norm_det_updateRow_paddedLeadingRows {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)}
    {γ : S.G E} [HasPrimitiveRoot5040 E] (h : S.HasCellRank j γ) :
    |(Algebra.norm ℚ ((paddedLeadingRows j (S.frameProducts γ)).updateRow 𝔰.top
        (S.frameProducts γ 𝔰.top)).det : ℝ)| =
      S.N ^ (2 * numInfPlaces E) * S.normalizedLeadingMinorNorm j γ := by
  by_cases hj : 𝔰.ϱ < j.val
  · have h_row : S.frameProducts γ 𝔰.top = paddedLeadingRows j (S.frameProducts γ) 𝔰.top := by
      ext b
      simp [paddedLeadingRows, hj]
    rw [h_row, updateRow_eq_self, det_paddedLeadingRows, normalizedLeadingMinorNorm, show j.val - 𝔰.ϱ = 1 by omega,
      mul_one, mul_div_cancel₀ _ (by simp [S.N_prime.ne_zero])]
  -- Below the top rank, the last column `y` of the inverse of the padded matrix gives a shared
  -- vector `γ z + … = ζ z + …` with `ζ ζ̄ = 1`, and the last row of `Z` sends `y` to `-N ζ`.
  let y : Fin (𝔰.ϱ + 1) → E := col (paddedLeadingRows j (S.frameProducts γ))⁻¹ 𝔰.top
  let x := paddedInverseMovedFrameCoords j γ 𝔰.top
  have hxy : frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y :=
    h.paddedInverseMovedFrameCoords_spec (not_lt.1 hj)
  have h_padded : paddedLeadingRows j (S.frameProducts γ) *ᵥ y = Pi.single 𝔰.top 1 := by
    simp only [y, ← mulVec_single_one, mulVec_mulVec, h.paddedLeadingRows_mul_inv, one_mulVec]
  have hy_top : y 𝔰.top = 1 := by
    simpa [paddedLeadingRows, mulVec, dotProduct, hj] using congrFun h_padded 𝔰.top
  have h_last : S.frameProducts γ 𝔰.top ⬝ᵥ y = -S.N * x 𝔰.top := by
    simpa [mulVec] using congrFun (frameProducts_mulVec_of_frameImage_eq hxy) 𝔰.top
  have h_unit (v : NumberField.InfinitePlace E) : ‖Φ v (x 𝔰.top)‖ ^ 2 = 1 := by
    simpa [hy_top, sq] using
      congrArg (fun t : E ↦ ‖Φ v t‖) (star_mul_last_eq_of_frameImage_eq hxy)
  rw [det_updateRow_of_mulVec_eq_single h_padded, det_paddedLeadingRows, h_last, normalizedLeadingMinorNorm,
    show j.val - 𝔰.ϱ = 0 by omega, abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq]
  simp [mul_pow, h_unit, Finset.prod_mul_distrib, ← pow_mul]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity.
Let `Z = S.frameProducts γ` be the matrix of products of the frame `f = (e₁, …, e_ϱ, z)` with `γ f`,
and let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of `f` and
`γ f` share a vector with leading coefficients `ζ` and `1` (one `ζ` with `ζ ζ̄ = 1`), the leading
minor `D_j` of order `j` of `Z` is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then
the absolute norm of `S.leadingAndLastMinor j γ`, the minor of `Z` on the first `j` rows and columns and
the last one, is `N ^ (2 r) * S.normalizedLeadingMinorNorm j γ`. Here `N = S.N` is the prime of the data `S`, and
`S.normalizedLeadingMinorNorm j γ` is the absolute norm of `D_j`, divided by `N ^ (2 r)` when `j = ϱ + 1`. -/
lemma HasCellRank.abs_norm_leadingAndLastMinor {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) :
    |(Algebra.norm ℚ (S.leadingAndLastMinor j γ) : ℝ)| = S.N ^ (2 * numInfPlaces E) * S.normalizedLeadingMinorNorm j
      γ := by
  -- Completing the rows of the subframe by rows of the identity matrix keeps the determinant.
  have h_rows : of ((leadingAndLastFrameIndices j).piecewise (S.frameProducts γ).row
      (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E).row) =
      (paddedLeadingRows j (S.frameProducts γ)).updateRow 𝔰.top (S.frameProducts γ 𝔰.top) := by
    ext a b
    by_cases ha : a = 𝔰.top <;>
      simp [Finset.piecewise, row, paddedLeadingRows, ha, ite_apply, Matrix.one_apply]
  rw [leadingAndLastMinor, ← det_piecewise_one_eq_submatrix_det, h_rows,
    hγ.abs_norm_det_updateRow_paddedLeadingRows]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity,
let `N = S.N` be the prime of the data `S`, and let `γ` have the cell rank `j`. Put
`k = S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`. Take the rows `a = 1, …, ϱ` of the matrix of
products of the frame `f = (e₁, …, e_ϱ, z)` with `k f`; `S.leadingIsotropicRowsIndex j k` is the index, in
the lattice that they span, of the lattice spanned by the first `j` of them. Then the gauge
`𝗀♯ = S.indexNormalizedBorderedMinorNorm j c c' γ` is `N ^ r * S.normalizedLeadingMinorNorm j γ` divided by the product of these indices at
`k` and at `k⁻¹`. -/
lemma HasCellRank.indexNormalizedBorderedMinorNorm_eq {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.indexNormalizedBorderedMinorNorm j c c' γ = S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ /
      (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by
  have hN : (S.N : ℝ) ^ numInfPlaces E ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 S.N_prime.ne_zero)
  -- The norm of the minor has the factor `N ^ (2 r)`, and one `N ^ r` cancels.
  have h_norm : |(Algebra.norm ℚ (S.leadingAndLastMinor j γ) : ℝ)| =
      S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ * S.N ^ numInfPlaces E := by
    rw [hγ.abs_norm_leadingAndLastMinor]
    ring
  rw [indexNormalizedBorderedMinorNorm, h_norm, mul_div_mul_right _ _ hN]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity,
let `N = S.N` be the prime of the data `S`, and let `γ` have the cell rank `j`. Let `m` be the
larger of `N ^ r * S.normalizedLeadingMinorNorm j γ` and `S.termDiscNorm γ`, the product of the absolute values of
`𝗀(γ) = S.termDisc γ` at the infinite places. Put
`k = S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`. Take the rows `a = 1, …, ϱ` of the matrix of
products of the frame `f = (e₁, …, e_ϱ, z)` with `k f`; `S.leadingIsotropicRowsIndex j k` is the index, in
the lattice that they span, of the lattice spanned by the first `j` of them. Then
`S.maxMinorGaugeAndDiscNorm j c c' γ` is `m` divided by the product of these indices at `k` and at `k⁻¹`. -/
lemma HasCellRank.maxMinorGaugeAndDiscNorm_eq {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.maxMinorGaugeAndDiscNorm j c c' γ =
      (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ) /
      (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by
  rw [maxMinorGaugeAndDiscNorm, hγ.indexNormalizedBorderedMinorNorm_eq, ← max_div_div_right (by positivity), max_comm]
  by_cases h_disc : S.termDisc γ = 0
  · simp [termDiscNorm, h_disc]
  · -- At the top rank both indices are `1`.
    obtain rfl : j = ⊤ := hγ.unique (hasCellRank_last h_disc)
    simp [leadingIsotropicRowsIndex_top]

end PoincareMap.BesselSeriesData

end LastRow

end
