module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.OrthogonalQuotientGram
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# The discriminant of the first link lattice

The Gram matrix on the orthogonal quotient gives lifts of the link lattice
with a controlled discriminant. The bounds use the indices of the leading
rows and of the saturation of the pair of frames.

## Relation to the literature

Source: new. Part of the gain for pairs of terms in the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : BesselSeriesData E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

variable [Fintype τ]

/-- Let `γ` be a rational element of cell rank `j` whose adelic form
`k = S.translateByClassReps c c' γ` keeps the standard lattice `Λ₀` and has the image `t` under the
reduction map `S.reduction` to the finite group `S.ResidueGL`. Let the columns of `v` be a basis of
the link of `γ`, and let `A` be the span of the isotropic `e₁, …, e_ϱ`. Let `w` be the product of
three lattice indices: `leadingIsotropicRowsIndex j k`, the same for `k⁻¹`, and `framePairSaturationIndex k`. Then for
some invertible finite-adelic `e` the columns of `v e` have integral lifts, and the squared
discriminant `linkDiscSq` of their lattice, times `w ^ 2`, is at most the square of
`S.normalizedLeadingMinorNorm j γ`, which is `Nm (S.leadingAndLastMinor j γ) / N ^ (2 f)` for `-N` the norm of the last
frame vector and `f` the number of infinite places. Moreover `w ≠ 0`, that is, the three indices are
finite. -/
lemma exists_lifts_linkDiscSq_le [HasPrimitiveRoot5040 E] [DecidableEq τ]
    {t : S.ResidueGL} (hγ : γ ∈ S.termsOver c t c')
    (hj : S.HasCellRank j γ) {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hv : HasLeftInv v) (hL : colSpan v = link γ) :
    let k : S.GFin := S.translateByClassReps c c' γ
    let w : ℝ := S.leadingIsotropicRowsIndex j k * S.leadingIsotropicRowsIndex j k⁻¹ * S.framePairSaturationIndex k
    ∃ e : GL τ (𝔸f E),
      HasIntegralOrthogonalLinkLifts c γ (finAdeleMatrix v * e.val) ∧
      S.linkDiscSq v e * w ^ 2 ≤ S.normalizedLeadingMinorNorm j γ ^ 2 ∧
      w ≠ 0 := by
  -- Pass to the unimodular lattice `(Λ ∩ I^⊥)/(Λ ∩ I)`, and take for `v e` the lattice of the
  -- vectors whose lifts have integral classes.
  intro k w
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j ⊕ τ) E,
      IsOrthogonalLift j γ v u :=
    exists_orthogonal_lift hj hL
  obtain ⟨r, y, ⟨l, hl⟩, hy_orth, h_card⟩ : ∃ (r : ℕ) (y : Matrix 𝔰.BesselIndex (Fin r) E),
      HasLeftInv (fromCols u.toCols₁ y) ∧ u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
        card 𝔰.BesselIndex = card (IsotropicIndexAtOrAbove j ⊕ Fin r) + card (IsotropicIndexAtOrAbove j) :=
    hu.exists_basis_orthogonal
  let ι₀ : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j) (𝔸f E) :=
    S.classCoord c * finAdeleMatrix u.toCols₁
  let y' : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E) := S.classCoord c * finAdeleMatrix y
  let M := fromCols ι₀ y'
  let L := finAdeleMatrix l * (classBasis c).val
  have hL' : L * M = 1 := by
    dsimp only [L, M]
    rw [← mul_fromCols, ← fromCols_map]
    simp [classCoord, ← Matrix.map_mul, hl, Matrix.mul_assoc]
  have hy'_orth : ι₀ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * fromCols ι₀ y' = 0 := by
    rw [← mul_fromCols, ← fromCols_map, classCoord_gram, hy_orth]
    simp
  -- Compute the integral triangular normalization and its left inverse by Hermite reduction.
  obtain ⟨rowOrder, -, h_rowOrder⟩ := ValuationPairOps.exists_fullOrder 𝔰.BesselIndex
  obtain ⟨colOrder, h_nodup, h_colOrder⟩ := ValuationPairOps.exists_fullOrder (IsotropicIndexAtOrAbove j ⊕ Fin r)
  let split := ValuationPairOps.finAdele (E := E)
  let blocks := primitiveBlocks split rowOrder colOrder h_rowOrder h_colOrder h_nodup M L hL'
  let a := blocks.1
  let e₀ := blocks.2.1
  let z := blocks.2.2
  let b := split.primitiveMultiplier rowOrder colOrder h_rowOrder h_colOrder h_nodup M L hL' (0 ⊕ᵥ 1)
  let Q := split.primitiveLeftInverse rowOrder colOrder M (0 ⊕ᵥ 1)
  obtain ⟨h_tri, h_int, hQ_int, hQ⟩ :=
    split.primitiveMultiplier_leftInverse_spec rowOrder colOrder h_rowOrder h_colOrder h_nodup
      M L hL' (0 ⊕ᵥ 1)
  have h_blocks : fromBlocks a.val z 0 e₀.val = b.val :=
    fromBlocks_upperBlockUnits b (Matrix.ext fun _ _ ↦ h_tri (_root_.zero_lt_one : (0 : ℕ) < 1))
  let B := quotientBasisRepresentatives ι₀ y' z e₀
  let q := Q.toRows₂
  obtain ⟨hι_int, hq⟩ : IsIntMatrix (Ô E) (ι₀ * a.val) ∧
      IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram (ι₀ * a.val) B q :=
    quotientBasisRepresentatives_spec S.isUnimodular_latticeMiddle.splitGram hy'_orth h_card
      a e₀ z (by rwa [h_blocks]) Q hQ_int (by rwa [h_blocks])
  obtain ⟨w', h_rep, h_image⟩ : ∃ w' : Matrix (IsotropicIndexAtOrAbove j ⊕ τ) τ (𝔸f E),
      B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w' ∧
        finAdeleMatrix (linkMatrix γ * u) * w' = finAdeleMatrix v :=
    hu.exists_mul_classOf_eq_and_linkMatrix_mul_eq hq
  obtain ⟨J, hJ⟩ : HasLeftInv (classOf c q u.toCols₂) := by
    obtain ⟨l', hl'⟩ := hv
    have h_coord : finAdeleMatrix (linkMatrix γ) * (classBasis c).val *
        (S.classCoord c * finAdeleMatrix u) = finAdeleMatrix (linkMatrix γ * u) := by
      simp [classCoord, Matrix.mul_assoc]
    refine ⟨finAdeleMatrix l' * (finAdeleMatrix (linkMatrix γ) * (classBasis c).val * B), ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ B, h_rep, ← Matrix.mul_assoc _ _ w', h_coord,
      h_image, ← Matrix.map_mul, hl']
    simp
  obtain ⟨rows, -, hr⟩ := ValuationPairOps.exists_fullOrder (Fin r)
  obtain ⟨cols, hn, hc⟩ := ValuationPairOps.exists_fullOrder τ
  let Y := classOf c q u.toCols₂
  let e := split.primitiveMultiplier rows cols hr hc hn Y J hJ
  have h_prim : IsPrimitiveMatrix (Ô E) (Y * e.val) :=
    (primitivePreimageLattice_spec split rows cols hr hc hn J hJ).2
  have hk_int : IsIntMatrix (Ô E) (framePair k) :=
    isIntMatrix_framePair (termsOver.isIntMatrix_translateByClassReps hγ)
  have h_rank : card (Fin r) = card (IsotropicIndexBelow j ⊕ IsotropicIndexBelow j) + card τ := by
    have h_link : card τ = card 𝔰.κ + 1 := by rw [card_eq_finrank_colSpan hv, hL, finrank_link]
    have h_levels : card (IsotropicIndexBelow j) + card (IsotropicIndexAtOrAbove j) = 𝔰.ϱ := by
      rw [← card_sum, card_congr (sumCompl fun a : Fin 𝔰.ϱ ↦ a.1 < j), Fintype.card_fin]
    simp only [card_sum, Fintype.card_unit, Fintype.card_fin] at h_card ⊢
    omega
  let latticeIndex : ℕ := submoduleIndex (intVectors (Ô E) (IsotropicIndexBelow j ⊕ IsotropicIndexBelow j))
    (preimageLattice (Ô E) (q * listPair j k))
  obtain ⟨h_eq, h_span⟩ : S.linkDiscSq v e * latticeIndex ^ 2 = S.normalizedLeadingMinorNorm j γ ^ 2 ∧
      ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ, (q * isotropicFramePair k).col x ∈ colSpan (q * listPair j k) :=
    hu.linkDiscSq_mul_sq_eq hq hj hk_int h_rank h_prim
  have h_frames : (ι₀ * a.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * framePair k = 0 := by
    rw [← classCoord_mul_framePair (c := c) (c' := c')]
    exact classCoord_orthogonal hu.toCols₁_mul_framePair a
  have h_dvd : S.leadingIsotropicRowsIndex j k * S.leadingIsotropicRowsIndex j k⁻¹ * S.framePairSaturationIndex k ∣
      latticeIndex :=
    leadingIsotropicRowsIndex_mul_dvd_submoduleIndex hq hk_int h_frames
      (hu.col_mem_colLattice_isotropicFramePair hι_int k) h_span
  -- As the minor is not zero, the index is finite, so its divisor is nonzero and at most as large.
  have h_index_ne : latticeIndex ≠ 0 := by
    intro h_zero
    have h_minor : S.normalizedLeadingMinorNorm j γ ^ 2 = 0 := by
      rw [← h_eq, h_zero]
      simp
    exact (pow_pos hj.normalizedLeadingMinorNorm_pos 2).ne' h_minor
  obtain ⟨h_ne, h_le⟩ :
      S.leadingIsotropicRowsIndex j k * S.leadingIsotropicRowsIndex j k⁻¹ * S.framePairSaturationIndex k ≠ 0 ∧
        S.leadingIsotropicRowsIndex j k * S.leadingIsotropicRowsIndex j k⁻¹ * S.framePairSaturationIndex k ≤
          latticeIndex :=
    ne_zero_and_le_of_dvd h_index_ne h_dvd
  have h_lift_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u * (w' * e.val)) := by
    rw [← Matrix.mul_assoc, ← h_rep, Matrix.mul_assoc]
    obtain ⟨hn_int, -⟩ := h_prim
    exact hq.isIntMatrix_basis.mul hn_int
  have h_lift_image :
      finAdeleMatrix (linkMatrix γ * u) * (w' * e.val) = finAdeleMatrix v * e.val := by
    rw [← Matrix.mul_assoc, h_image]
  refine ⟨e, ⟨IsotropicIndexAtOrAbove j ⊕ τ, inferInstance, u, w' * e.val, hu.orthogonal, h_lift_int,
    h_lift_image⟩, ?_, ?_⟩
  · unfold w
    rw [← h_eq, linkDiscSq]
    gcongr
    exact_mod_cast h_le
  · unfold w
    exact_mod_cast h_ne

/-- For a term `γ` of cell rank `j` from `c'` to `c`, with reduction `s`, the lattice indices
`leadingIsotropicRowsIndex` at `k = h_c⁻¹ γ h_c'` and at `k⁻¹` and `framePairSaturationIndex` at `k` are finite,
that is, nonzero (an infinite index is `0`). -/
lemma leadingIsotropicRowsIndex_mul_framePairSaturationIndex_ne_zero [HasPrimitiveRoot5040 E]
    {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) * S.leadingIsotropicRowsIndex j
      (S.translateByClassReps c c' γ)⁻¹ *
      S.framePairSaturationIndex (S.translateByClassReps c c' γ) ≠ 0 := by
  obtain ⟨hv_inv, hv_span⟩ := linkBasisMatrixOfStandardSource_spec γ
  obtain ⟨-, -, -, h_ne⟩ := exists_lifts_linkDiscSq_le hγ hj ⟨_, hv_inv⟩ hv_span
  exact_mod_cast h_ne

/-- For a term of cell rank `j`, the index `leadingIsotropicRowsIndex` at `h_c⁻¹ γ h_c'` is finite, hence
positive. -/
lemma leadingIsotropicRowsIndex_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) :=
  (left_ne_zero_of_mul (left_ne_zero_of_mul
    (leadingIsotropicRowsIndex_mul_framePairSaturationIndex_ne_zero hγ hj))).pos
/-- For a term of cell rank `j`, the index `leadingIsotropicRowsIndex` at the inverse of `h_c⁻¹ γ h_c'` is
finite, hence positive. -/
lemma leadingIsotropicRowsIndex_inv_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
  (right_ne_zero_of_mul (left_ne_zero_of_mul
    (leadingIsotropicRowsIndex_mul_framePairSaturationIndex_ne_zero hγ hj))).pos
/-- For a term `γ` over `(c, s, c')` (`termsOver`) of cell rank `j`, the index `framePairSaturationIndex` at
`h_c⁻¹ γ h_c'` is finite, hence positive. -/
lemma framePairSaturationIndex_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) :
    0 < S.framePairSaturationIndex (S.translateByClassReps c c' γ) :=
  (right_ne_zero_of_mul (leadingIsotropicRowsIndex_mul_framePairSaturationIndex_ne_zero hγ hj)).pos

/-- The gauge `maxMinorGaugeAndDiscNorm` of a term of cell rank `j` is positive: it is the larger of
`termDiscNorm` and `N ^ f` times the norm `normalizedLeadingMinorNorm` of the leading minor (`f` the number of
infinite places), divided by two positive indices. -/
lemma maxMinorGaugeAndDiscNorm_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) :
    0 < S.maxMinorGaugeAndDiscNorm j c c' γ := by
  have h_minor : 0 < S.normalizedLeadingMinorNorm j γ := hj.normalizedLeadingMinorNorm_pos
  have hN : 0 < S.N := S.N_prime.pos
  have h_indices : 0 < (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) : ℝ) *
      S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
    mul_pos (Nat.cast_pos.2 (leadingIsotropicRowsIndex_pos hγ hj))
      (Nat.cast_pos.2 (leadingIsotropicRowsIndex_inv_pos hγ hj))
  have h_top : 0 < (S.N : ℝ) ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ := by positivity
  rw [hj.maxMinorGaugeAndDiscNorm_eq]
  exact div_pos (lt_sup_of_lt_right h_top) h_indices

end PoincareMap.BesselSeriesData
