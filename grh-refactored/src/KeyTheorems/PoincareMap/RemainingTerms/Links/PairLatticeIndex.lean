module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.LinkCongruenceBounds
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# The lattice common to two terms

The frame congruence controls the pairing of vectors in one term lattice with
the frame moved by the other term. This compares the index from the first
lattice to the common lattice with the frame saturation index.

## Relation to the literature

Source: new. Part of the gain for pairs of terms in the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Module Pointwise ComplexOrder

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
  {j j' : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {γ γ' : S.G E} {s : S.ResidueGL} {x : ℕ}

/-! ### The index -/

/-- Let `T` be a Gram matrix on the middle space `X₀ ⊕ ⟨z⟩` of the shape `𝔰`, and `T.splitGram` the
form of `𝔰.ϱ` hyperbolic planes `eᵢ, e*ᵢ` with `T` on the middle. Let `k` be a matrix indexed by
`𝔰.BesselIndex`. Let `a ⊕ᵥ (m ⊕ᵥ 0)` be a vector with coordinates `a` on `e₁, …, e_ϱ`, `m` on the
middle (indexed by `𝔰.MiddleIndex`) and `0` on `e*₁, …, e*_ϱ`. Its products with `frameImage k`, the
image under `k` of the frame `e₁, …, e_ϱ, z`, have two parts. One part pairs `a` with
`isotropicRows (T.frameGram k)`, the rows for `e₁, …, e_ϱ` of the matrix of products of the frame
with its image. The other part pairs `m` with `movedFrameMiddleCoords k`, the middle parts of that image,
through `T`. -/
lemma frameImage_conjTranspose_mulVec {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R}
    (k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (a : Fin 𝔰.ϱ → R) (m : 𝔰.MiddleIndex → R) :
    ((frameImage k)ᴴ * T.splitGram) *ᵥ (a ⊕ᵥ (m ⊕ᵥ 0)) =
      (isotropicRows (T.frameGram k))ᴴ *ᵥ a + ((movedFrameMiddleCoords k)ᴴ * T) *ᵥ m := by
  have h_form : T.splitGram *ᵥ (a ⊕ᵥ (m ⊕ᵥ 0)) = (0 : Fin 𝔰.ϱ → R) ⊕ᵥ (T *ᵥ m ⊕ᵥ a) :=
    splitGram_mulVec _
  rw [← mulVec_mulVec, ← mulVec_mulVec m, h_form]
  generalize T *ᵥ m = m'
  ext b
  simp [mulVec, dotProduct, frameGram, splitGram, mul_apply, add_comm, fromBlocks_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.one_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Let `t` be a vector of `A ⊕ X₀` whose part `v` in `X₀` lies in `commonLinkX₀Projection γ γ'`, the vectors of
`X₀` that are the first entry of a pair, orthogonal to `z`, lying in the links of both `γ` and `γ'`.
If `t` is orthogonal for the form `S.ratGram` to the frame `(γ e₁, …, γ e_ϱ, γ z)` of `γ`, then
`γ' γ⁻¹ t - t` lies in `A + γ' A`, the span of the columns of `isotropicFramePair γ'`. -/
lemma mulVec_sub_mem_colSpan_isotropicFramePair {a : Fin 𝔰.ϱ → E} {v : 𝔰.κ → E}
    (hv : v ∈ commonLinkX₀Projection γ γ') {t : 𝔰.BesselIndex → E} (ht : t = a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0))
    (h_orth : ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ t = 0) :
    (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ
        ((↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ t) - t ∈
      colSpan (isotropicFramePair γ') := by
  -- Take `t'` in `v + A` orthogonal to the frame of `γ'`. As the link isometries agree on `v`, the
  -- vector `γ⁻¹ t - γ'⁻¹ t'` lies in `A`, and `γ' γ⁻¹ t - t = (t' - t) + γ' (γ⁻¹ t - γ'⁻¹ t')`.
  let γinv : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ⁻¹ : S.G E)
  let γinv' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ'⁻¹ : S.G E)
  obtain ⟨h_inv_dual, h_inv_z⟩ :
      (∀ b : Fin 𝔰.ϱ, (γinv *ᵥ t) (eStar b) = 0) ∧ (γinv *ᵥ t) 𝔰.z = 0 :=
    (frameImage_conjTranspose_mulVec_eq_zero_iff γ t).1 h_orth
  obtain ⟨ht_dual, ht_z, ht_part⟩ :
      (∀ b : Fin 𝔰.ϱ, t (eStar b) = 0) ∧ t 𝔰.z = 0 ∧ t ∘ 𝔰.indexX₀ = v := by
    rw [ht]
    exact ⟨fun _ ↦ rfl, rfl, rfl⟩
  have ht_perp : t ∈ framePerp γ :=
    mem_framePerp.2 ⟨mem_isotropicPerp.2 ⟨ht_dual, h_inv_dual⟩, ht_z, h_inv_z⟩
  have hv_linked' : v ∈ preimageX₀UnderLinkIsometry γ' := (commonLinkX₀Projection_le_preimageX₀UnderLinkIsometry_inf γ γ' hv).2
  obtain ⟨⟨t', ht'_perp⟩, ht'_part : t' ∘ 𝔰.indexX₀ = v⟩ : v ∈ (framePerpToX₀ γ').range :=
    (range_framePerpToX₀ γ').ge hv_linked'
  obtain ⟨ht'_orth, ht'_z, h_inv_z'⟩ := mem_framePerp.1 ht'_perp
  obtain ⟨ht'_dual, h_inv_dual'⟩ := mem_isotropicPerp.1 ht'_orth
  have h_images : (((γinv *ᵥ t) ∘ 𝔰.indexX₀) ⊕ᵥ 0 : 𝔰.MiddleIndex → E) =
      ((γinv' *ᵥ t') ∘ 𝔰.indexX₀) ⊕ᵥ 0 := by
    rw [← linkIsometry_comp_indexX₀ ht_perp, ← linkIsometry_comp_indexX₀ ht'_perp, ht_part,
      ht'_part, (mem_commonLinkX₀Projection.1 hv).2]
  have h_fst : t' - t ∈ mapStandardIsotropicSpan 1 := by
    rw [mem_mapStandardIsotropicSpan_one]
    rintro ((i | i) | b)
    · exact sub_eq_zero.2 (congrFun (ht'_part.trans ht_part.symm) i)
    · exact sub_eq_zero.2 (ht'_z.trans ht_z.symm)
    · exact sub_eq_zero.2 ((ht'_dual b).trans (ht_dual b).symm)
  have h_snd : γinv *ᵥ t - γinv' *ᵥ t' ∈ mapStandardIsotropicSpan 1 := by
    rw [mem_mapStandardIsotropicSpan_one]
    rintro ((i | i) | b)
    · exact sub_eq_zero.2 (congrFun h_images (.inl i))
    · exact sub_eq_zero.2 (h_inv_z.trans h_inv_z'.symm)
    · exact sub_eq_zero.2 ((h_inv_dual b).trans (h_inv_dual' b).symm)
  have h_decomp : (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ (γinv *ᵥ t) - t =
      t' - t +
        (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E).mulVecLin (γinv *ᵥ t - γinv' *ᵥ t') := by
    simp [γinv', mulVec_sub]
  rw [colSpan_isotropicFramePair, mapStandardIsotropicSpan_eq_map (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E),
    h_decomp]
  exact Submodule.add_mem_sup h_fst (Submodule.mem_map_of_mem h_snd)

/-- Coefficients `W, Z` for `D = F * W + Z * Q`, where `D = (γ' * γ⁻¹ - 1) * P`,
`F = isotropicFramePair γ'` and `Q = frameImage γᴴ * S.ratGram * P`.
For a generalized inverse `qInv`, the projection `1 - qInv.toMatrix' * Q` has image in the
kernel of `Q`. Apply `pairInv` to the columns of `D` on that projection to obtain `W`.
The name `framePairComparison` referred to the difference between the two frame translates. -/
noncomputable def frameDifferenceCoefficients {r : ℕ}
    (P : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin r) E)
    (qInv : ((Fin (𝔰.ϱ + 1)) → E) →ₗ[E] (Fin 𝔰.ϱ ⊕ Fin r) → E)
    (pairInv : (𝔰.BesselIndex → E) →ₗ[E] (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) → E) :
    Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ ⊕ Fin r) E ×
      Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E :=
  let Q := (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P
  let D := ((↑(γ' * γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1) * P
  (columnPreimages pairInv (D * (1 - qInv.toMatrix' * Q)), D * qInv.toMatrix')

omit [HasPrimitiveRoot5040 E] in
lemma frameDifferenceCoefficients_spec {r : ℕ} {p : Matrix 𝔰.κ (Fin r) E}
    (hp : colSpan p ≤ commonLinkX₀Projection γ γ')
    (P : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin r) E)
    (qInv : ((Fin (𝔰.ϱ + 1)) → E) →ₗ[E] (Fin 𝔰.ϱ ⊕ Fin r) → E)
    (pairInv : (𝔰.BesselIndex → E) →ₗ[E] (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) → E)
    (hP : P = fromBlocks 1 0 0 (fromRows (fromRows p 0) 0))
    (h_qInv : ∀ v, let Q := (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P
      Q *ᵥ qInv (Q *ᵥ v) = Q *ᵥ v)
    (h_pairInv : ∀ v, isotropicFramePair γ' *ᵥ pairInv (isotropicFramePair γ' *ᵥ v) =
      isotropicFramePair γ' *ᵥ v) :
    let C := frameDifferenceCoefficients (γ := γ) (γ' := γ') P qInv pairInv
    ((↑(γ' * γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1) * P =
      isotropicFramePair γ' * C.1 +
        C.2 * ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P) := by
  let m : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ' * γ⁻¹ : S.G E)
  set Q : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ ⊕ Fin r) E :=
    (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P with hQ
  set K : Matrix (Fin 𝔰.ϱ ⊕ Fin r) (Fin 𝔰.ϱ ⊕ Fin r) E := 1 - qInv.toMatrix' * Q with hK
  have h_col (i : Fin 𝔰.ϱ ⊕ Fin r) :
      ((m - 1) * P * K).col i ∈ colSpan (isotropicFramePair γ') := by
    have h_ker : Q *ᵥ K.col i = 0 := by
      rw [hK, ← mulVec_single_one, sub_mulVec, one_mulVec,
        ← mulVec_mulVec (Pi.single i 1) qInv.toMatrix' Q, LinearMap.toMatrix'_mulVec, mulVec_sub,
        h_qInv, sub_self]
    have hp_mem : p *ᵥ (K.col i ∘ Sum.inr) ∈ commonLinkX₀Projection γ γ' :=
      hp (LinearMap.mem_range_self p.mulVecLin _)
    have h_shape : P *ᵥ K.col i =
        K.col i ∘ Sum.inl ⊕ᵥ ((p *ᵥ (K.col i ∘ Sum.inr) ⊕ᵥ 0) ⊕ᵥ 0) := by
      rw [hP, fromBlocks_mulVec, fromRows_mulVec, fromRows_mulVec]
      simp
    have h_orth : ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ
        (P *ᵥ K.col i) = 0 := by
      rw [mulVec_mulVec, ← hQ, h_ker]
    have h_mem : m *ᵥ P *ᵥ K.col i - P *ᵥ K.col i ∈ colSpan (isotropicFramePair γ') := by
      have h_factor : m = (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) * (γ⁻¹ : S.G E) := rfl
      rw [h_factor, ← mulVec_mulVec]
      exact mulVec_sub_mem_colSpan_isotropicFramePair hp_mem h_shape h_orth
    have h_eq : ((m - 1) * P * K).col i = (m - 1) *ᵥ P *ᵥ K.col i := by
      rw [mulVec_mulVec]
      rfl
    rwa [h_eq, sub_mulVec, one_mulVec]
  let w := columnPreimages pairInv ((m - 1) * P * K)
  have hw : isotropicFramePair γ' * w = (m - 1) * P * K :=
    columnPreimages_spec pairInv h_pairInv h_col
  calc
    (m - 1) * P = ((m - 1) * P) * (K + qInv.toMatrix' * Q) := by
      rw [hK, sub_add_cancel, Matrix.mul_one]
    _ = isotropicFramePair γ' * w + ((m - 1) * P * qInv.toMatrix') * Q := by
      rw [Matrix.mul_add, ← hw, ← Matrix.mul_assoc ((m - 1) * P) qInv.toMatrix' Q]

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `p` lie in `commonLinkX₀Projection γ γ'` and let those of `P` be the `e_a` and the
columns of `p`. Then `(γ' γ⁻¹ - 1) P = F W + Z Q` for some matrices `W` and `Z`. Here the columns of
`F = isotropicFramePair γ'` are the `e_a` and the `γ' e_a`, and `Q` is the matrix of products of `P`
with the frame `(γ e₁, …, γ e_ϱ, γ z)` for the form `S.ratGram`. -/
lemma exists_sub_one_mul_eq_isotropicFramePair_mul_add {r : ℕ} {p : Matrix 𝔰.κ (Fin r) E}
    (hp : colSpan p ≤ commonLinkX₀Projection γ γ') {P : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin r) E}
    (hP : P = fromBlocks 1 0 0 (fromRows (fromRows p 0) 0)) :
    ∃ (W : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ ⊕ Fin r) E)
      (Z : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E),
      ((↑(γ' * γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1) * P =
        isotropicFramePair γ' * W +
          Z * ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P) := by
  let Q := (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P
  obtain ⟨qInv, hq⟩ := exists_generalized_inverse Q.mulVecLin
  obtain ⟨pairInv, hpInv⟩ := exists_generalized_inverse (isotropicFramePair γ').mulVecLin
  let C := frameDifferenceCoefficients (γ := γ) (γ' := γ') P qInv pairInv
  exact ⟨C.1, C.2, frameDifferenceCoefficients_spec hp P qInv pairInv hP hq hpInv⟩

omit [HasPrimitiveRoot5040 E] in
/-- The matrix `S.classCoord c`, which passes to the coordinates of the lattice of `c`, intertwines
the rational matrix `δ` with `S.translateByClassReps c c δ`. -/
lemma translateByClassReps_mul_classCoord (δ : S.G E) :
    (S.translateByClassReps c c δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) * S.classCoord c =
      S.classCoord c * finAdeleMatrix (δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) := by
  rw [coe_translateByClassReps, classCoord, Units.val_mul, Units.val_mul, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]
  rfl

omit [HasPrimitiveRoot5040 E] in
/-- The adelic form of `mulVec_sub_mem_colSpan_isotropicFramePair`, in the coordinates of the
lattice of `c`. Let `y` be a vector of `A ⊕ X₀` whose part in `X₀` is an adelic vector `v` of the
lattice of `commonLinkX₀Projection γ γ'`. If `y` is orthogonal to the frame of `γ`, then `(γ' γ⁻¹ - 1) y` lies
in `A + γ' A`. Here each term acts by its `S.translateByClassReps`. -/
lemma sub_one_mulVec_mem_colSpan_isotropicFramePair {a : Fin 𝔰.ϱ → 𝔸f E} {v : 𝔰.κ → 𝔸f E}
    (hv : v ∈ saturatedLattice (S.gram_classCoordX₀ c) (commonLinkX₀Projection γ γ'))
    {y : 𝔰.BesselIndex → 𝔸f E} (hy : y = a ⊕ᵥ (S.classCoordX₀ c *ᵥ v ⊕ᵥ 0))
    (h_orth : ((frameImage (S.translateByClassReps c c' γ :
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
      (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ y = 0) :
    ((S.translateByClassReps c c (γ' * γ⁻¹) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1) *ᵥ y ∈
      colSpan (isotropicFramePair (S.translateByClassReps c c' γ')) := by
  let p := subspaceColumnBasis (commonLinkX₀Projection γ γ')
  let e := sublatticeMultiplier (S.gram_classCoordX₀ c) (commonLinkX₀Projection γ γ')
  have hp := (subspaceColumnBasis_spec (commonLinkX₀Projection γ γ')).2
  have h_basis := sublatticeBasis_eq (S.gram_classCoordX₀ c) (commonLinkX₀Projection γ γ')
  obtain ⟨r, -, hr⟩ := hv
  have hv_eq : v = finAdeleMatrix p *ᵥ (e.val *ᵥ r) := by
    rw [← hr, h_basis, mulVec_mulVec]
    rfl
  set P : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin (finrank E (commonLinkX₀Projection γ γ'))) E :=
    fromBlocks 1 0 0 (fromRows (fromRows p 0) 0) with hP
  let m : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ' * γ⁻¹ : S.G E)
  let Q : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ ⊕ Fin (finrank E (commonLinkX₀Projection γ γ'))) E :=
    (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P
  obtain ⟨W, Z, h_split : (m - 1) * P = isotropicFramePair γ' * W + Z * Q⟩ :=
    exists_sub_one_mul_eq_isotropicFramePair_mul_add hp.le hP
  set ξ : Fin 𝔰.ϱ ⊕ Fin (finrank E (commonLinkX₀Projection γ γ')) → 𝔸f E := a ⊕ᵥ e.val *ᵥ r with hξ
  have hy_eq : y = (S.classCoord c * finAdeleMatrix P) *ᵥ ξ := by
    rw [hy, hv_eq, hP, hξ, classCoord_eq_fromBlocks, ← mulVec_mulVec]
    simp [fromBlocks_map, fromRows_map, fromBlocks_mulVec, fromRows_mulVec, fromCols_mulVec]
  have hξ_orth : finAdeleMatrix Q *ᵥ ξ = 0 := by
    unfold Q
    rw [← classCoord_gram c, ← frameImage_translateByClassReps (c' := c'), ← mulVec_mulVec, ← hy_eq,
      h_orth]
  have h_moved :
      ((S.translateByClassReps c c (γ' * γ⁻¹) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1) *
          (S.classCoord c * finAdeleMatrix P) =
        S.classCoord c * finAdeleMatrix ((m - 1) * P) := by
    rw [Matrix.sub_mul, ← Matrix.mul_assoc, translateByClassReps_mul_classCoord, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]
    simp [m, Matrix.map_sub]
  have h_map : finAdeleMatrix (isotropicFramePair γ' * W + Z * Q) =
      finAdeleMatrix (isotropicFramePair γ') * finAdeleMatrix W +
        finAdeleMatrix Z * finAdeleMatrix Q := by
    simp [Matrix.map_add]
  have h_image :
      ((S.translateByClassReps c c (γ' * γ⁻¹) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1) *ᵥ
          y =
        (S.classCoord c * finAdeleMatrix (isotropicFramePair γ')) *ᵥ (finAdeleMatrix W *ᵥ ξ) := by
    rw [hy_eq, mulVec_mulVec, h_moved, h_split, h_map, ← mulVec_mulVec ξ (S.classCoord c),
      add_mulVec, ← mulVec_mulVec ξ (finAdeleMatrix Z), hξ_orth, mulVec_zero, add_zero,
      ← mulVec_mulVec ξ, mulVec_mulVec (finAdeleMatrix W *ᵥ ξ)]
  rw [h_image, classCoord_mul_isotropicFramePair]
  exact LinearMap.mem_range_self (isotropicFramePair (S.translateByClassReps c c' γ')).mulVecLin _

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` lie in `S.termsOver c s c'`: rational elements with `h_c⁻¹ γ h_c'` in `K` that
reduce to `s`. Work in the coordinates in which the lattice `Λ` of `c` is that of the integral
vectors and `γ'` acts by `k = S.translateByClassReps c c' γ'`. Take `v` in `S.leftTermLatticeInCommonLink c c' γ γ'`,
the part of `L_γ = S.termLattice c c' γ` in `commonLinkX₀Projection γ γ'`. Its products with the frame
`(k e₁, …, k e_ϱ, k z)` are `M` times those of a vector of `Λ ∩ (A + k A)` plus `M` times those of a
vector of `Λ ∩ A`. So the image of the common part under this pairing lies in the sum of the two
lattices on the right. -/
lemma map_leftTermLatticeInCommonLink_le (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s c') :
    (S.leftTermLatticeInCommonLink c c' γ γ').map
        (((movedFrameMiddleCoords (S.translateByClassReps c c' γ' :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
          S.latticeMiddle (𝔸f E) * S.classCoordX₀ c).mulVecLin.restrictScalars (Ô E)) ≤
      (intVectors (Ô E) 𝔰.BesselIndex ⊓
          (colSpan (isotropicFramePair (S.translateByClassReps c c' γ'))).restrictScalars (Ô E)).map
          (S.ideleM •
            ((frameImage (S.translateByClassReps c c' γ' :
              Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
              (S.latticeMiddle (𝔸f E)).splitGram).mulVecLin.restrictScalars (Ô E)) ⊔
        S.ideleM • colLattice (Ô E)
          (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
            (S.translateByClassReps c c' γ')))ᴴ := by
  -- The vector `v` has a lift `y = v - M a`, `a ∈ Λ ∩ A`, orthogonal to the frame of `γ`. The
  -- element `m = γ' γ⁻¹` is congruent to `1` modulo `M`, and `m y` is orthogonal to the frame of
  -- `γ'`. So `v = M a + M w + m y` with `w = -M⁻¹ (m - 1) y` integral.
  rintro _ ⟨v, h_mem, rfl⟩
  obtain ⟨hv, hv_int, hv_products⟩ := h_mem
  let g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c' γ
  let g' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c' γ'
  let m : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c (γ' * γ⁻¹)
  obtain ⟨a, ha, h_products⟩ : ∃ a ∈ intVectors (Ô E) (Fin 𝔰.ϱ),
      S.ideleM • (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram g))ᴴ *ᵥ a =
        ((movedFrameMiddleCoords g)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) *ᵥ v := by
    obtain ⟨_, ⟨a, ha, rfl⟩, h_products⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv_products
    exact ⟨a, ha, h_products⟩
  set J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram with hJ
  set y : 𝔰.BesselIndex → 𝔸f E := -(S.ideleM • a) ⊕ᵥ (S.classCoordX₀ c *ᵥ v ⊕ᵥ 0) with hy
  have hy_int : y ∈ intVectors (Ô E) 𝔰.BesselIndex := by
    rintro (i | i | i)
    · exact neg_mem (mul_mem S.ideleM_mem (ha i))
    · exact hv_int i
    · exact zero_mem _
  have hy_orth : ((frameImage g)ᴴ * J) *ᵥ y = 0 := by
    rw [hy, hJ, frameImage_conjTranspose_mulVec, mulVec_mulVec, mulVec_neg, mulVec_smul,
      neg_add_eq_zero]
    exact h_products
  have h_one : γ' * γ⁻¹ ∈ S.termsOver c 1 c := by simpa using termsOver.mul h_over' (.inv h_over)
  have h_cong : IsIntMatrix (Ô E) (S.ideleM⁻¹ • (m - 1)) :=
    (S.principalLevel_eq_unitaryLevel.le h_one).2
  have h_span : (m - 1) *ᵥ y ∈ colSpan (isotropicFramePair (S.translateByClassReps c c' γ')) :=
    sub_one_mulVec_mem_colSpan_isotropicFramePair hv hy hy_orth
  have h_frame : frameImage g' = m * frameImage g := by
    have h_mul : S.translateByClassReps c c (γ' * γ⁻¹) * S.translateByClassReps c c' γ =
        S.translateByClassReps c c' γ' := by
      simp [translateByClassReps, mul_assoc]
    unfold g g' m
    rw [← frameImage_mul, h_mul]
  have hm_isometry : mᴴ * J * m = J := mem_U.1 (S.translateByClassReps c c (γ' * γ⁻¹)).property
  have hmy_orth : ((frameImage g')ᴴ * J) *ᵥ m *ᵥ y = 0 := by
    rw [h_frame, mulVec_mulVec, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc mᴴ, hm_isometry, hy_orth]
  set w : 𝔰.BesselIndex → 𝔸f E := -((S.ideleM⁻¹ • (m - 1)) *ᵥ y) with hw
  have hw_int : w ∈ intVectors (Ô E) 𝔰.BesselIndex := neg_mem (h_cong.mulVec hy_int)
  have hw_span : w ∈ colSpan (isotropicFramePair (S.translateByClassReps c c' γ')) := by
    rw [hw, smul_mulVec]
    exact neg_mem (Submodule.smul_mem _ (S.ideleM⁻¹).val h_span)
  have hw_products :
      S.ideleM • (((frameImage g')ᴴ * J) *ᵥ w) = ((frameImage g')ᴴ * J) *ᵥ y := by
    rw [hw, smul_mulVec, mulVec_neg, mulVec_smul, smul_neg, smul_inv_smul, sub_mulVec, one_mulVec,
      mulVec_sub, hmy_orth, zero_sub, neg_neg]
  have h_value : ((frameImage g')ᴴ * J) *ᵥ y =
      -(S.ideleM • (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram g'))ᴴ *ᵥ a) +
        ((movedFrameMiddleCoords g')ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) *ᵥ v := by
    rw [hy, hJ, frameImage_conjTranspose_mulVec, mulVec_mulVec, mulVec_neg, mulVec_smul]
  refine Submodule.mem_sup.2 ⟨_, Submodule.mem_map_of_mem ⟨hw_int, hw_span⟩, _,
    Submodule.smul_mem_pointwise_smul _ _ _ ⟨a, ha, rfl⟩, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.restrictScalars_apply, mulVecLin_apply]
  rw [hw_products, h_value]
  abel

omit [HasPrimitiveRoot5040 E] in
lemma pairLattice_eq_leftTermLatticeInCommonLink_inf :
    S.pairLattice c c' γ γ' = S.leftTermLatticeInCommonLink c c' γ γ' ⊓ S.termLattice c c' γ' := by
  rw [pairLattice, leftTermLatticeInCommonLink, inf_assoc]

omit [HasPrimitiveRoot5040 E] in
/-- **The index.** Let `γ`, `γ'` both lie in `S.termsOver c s c'`, with lattices `L_γ`, `L_γ'` given
by `S.termLattice`. The part of `L_γ` in `commonLinkX₀Projection γ γ'` is `S.leftTermLatticeInCommonLink c c' γ γ'`, and it
contains the common lattice `L₁₂ = S.pairLattice c c' γ γ'`, the part of `L_γ ∩ L_γ'` in that space.
The index of `L₁₂` in it (`submoduleIndex`) divides the torsion index of `γ'`: the index
`S.framePairSaturationIndex` of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)`, for the standard lattice `Λ`, the
isotropic space `A` and `k = S.translateByClassReps c c' γ'`. -/
lemma submoduleIndex_pairLattice_dvd_framePairSaturationIndex (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') :
    submoduleIndex (S.pairLattice c c' γ γ') (S.leftTermLatticeInCommonLink c c' γ γ') ∣
      S.framePairSaturationIndex (S.translateByClassReps c c' γ') := by
  have h_le : S.leftTermLatticeInCommonLink c c' γ γ' ≤ preimageLattice (Ô E) (S.classCoordX₀ c) :=
    inf_le_left.trans (saturatedLattice_le _ _)
  rw [pairLattice_eq_leftTermLatticeInCommonLink_inf, submoduleIndex_inf_of_le le_rfl, termLattice, classLatticeX₀,
    submoduleIndex_inf_comap _ h_le]
  refine submoduleIndex_dvd_of_le _ (colLattice_le ?_) (map_leftTermLatticeInCommonLink_le h_over h_over')
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c' γ'
  rintro (a | a)
  · -- The products of `e_a` with the frame are a column of the matrix that spans the lattice.
    have h_col : (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ.col a =
        ((frameImage k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ
          (isotropicFramePair (S.translateByClassReps c c' γ')).col (.inl a) := by
      funext b
      simp [k, frameGram, splitGram, mulVec_eq_sum, Finset.sum_apply, ite_apply, mul_apply,
        fromBlocks_conjTranspose, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        Matrix.one_apply]
    rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.restrictScalars_apply, mulVecLin_apply,
      ← h_col]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (col_mem_colLattice a)
  · -- The products of `k e_a` with the frame of `k` vanish, as `k` is an isometry.
    have h_isometry : kᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k =
        (S.latticeMiddle (𝔸f E)).splitGram := mem_U.1 (S.translateByClassReps c c' γ').property
    have h_zero : ((frameImage k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ
          (isotropicFramePair (S.translateByClassReps c c' γ')).col (.inr a) = 0 := by
      funext b
      calc
        _ = (kᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k) (𝔰.besselFrame b)
            (𝔰.besselFrame a.castSucc) := rfl
        _ = (S.latticeMiddle (𝔸f E)).splitGram (𝔰.besselFrame b) (𝔰.besselFrame a.castSucc) := by
          rw [h_isometry]
        _ = 0 := by cases b using Fin.lastCases <;> simp
    rw [Submodule.mem_comap, LinearMap.smul_apply,
      LinearMap.restrictScalars_apply, mulVecLin_apply, h_zero, smul_zero]
    exact zero_mem _

/-- Let `γ`, `γ'` lie in `S.termsOver c s c'` and have cell ranks `j`, `j'` (`S.HasCellRank`), where
`s` agrees (`S.Agrees`, a condition on the unipotent character). Then
`L₁₂ = S.pairLattice c c' γ γ'`, the part of `L_γ ∩ L_γ'` in `commonLinkX₀Projection γ γ'`, is a full lattice in
that subspace, and its discriminant `S.pairDiscriminant` is at most that of `S.leftTermLatticeInCommonLink`, the part
of `L_γ` there, times the torsion index of `γ'`, the index of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)`
for `k = S.translateByClassReps c c' γ'`. -/
lemma isLatticeOfRank_and_pairDiscriminant_le (h_agrees : S.Agrees s)
    (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    IsLatticeOfRank (finrank E (commonLinkX₀Projection γ γ')) (S.pairLattice c c' γ γ') ∧
    S.pairDiscriminant c c' γ γ' ≤
      discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') *
        S.framePairSaturationIndex (S.translateByClassReps c c' γ') := by
  obtain ⟨D⟩ : Nonempty (S.LinkComplementLattice c c' j 1 γ γ' (S.linkCorank γ γ')) :=
    nonempty_linkComplementLattice h_agrees h_over h_cell γ' (one_le_frameIntersectionPlaceNormProd s) (absurd rfl) (absurd rfl)
  have h_part : IsLatticeOfRank (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') :=
    D.isLatticeOfRank_leftTermLatticeInCommonLink
  obtain ⟨h_ne, h_le⟩ :
      submoduleIndex (S.pairLattice c c' γ γ') (S.leftTermLatticeInCommonLink c c' γ γ') ≠ 0 ∧
        submoduleIndex (S.pairLattice c c' γ γ') (S.leftTermLatticeInCommonLink c c' γ γ') ≤
          S.framePairSaturationIndex (S.translateByClassReps c c' γ') :=
    ne_zero_and_le_of_dvd (framePairSaturationIndex_pos h_over' h_cell').ne'
      (submoduleIndex_pairLattice_dvd_framePairSaturationIndex h_over h_over')
  have h_pair_le : S.pairLattice c c' γ γ' ≤ S.leftTermLatticeInCommonLink c c' γ γ' :=
    pairLattice_eq_leftTermLatticeInCommonLink_inf.trans_le inf_le_left
  obtain ⟨h_lattice, h_disc⟩ := h_part.of_le_and_discriminant_eq_mul_index h_pair_le h_ne
  refine ⟨h_lattice, ?_⟩
  rw [pairDiscriminant, h_disc]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 h_le) h_part.discriminant_pos.le

/-- Suppose `s` agrees (`S.Agrees s`), and `γ`, `γ'` are terms over `(c, s, c')` with cell ranks
`j`, `j'`. Then their common lattice `S.pairLattice c c' γ γ'` is a lattice of rank
`finrank E (commonLinkX₀Projection γ γ')`. -/
lemma isLatticeOfRank_pairLattice (h_agrees : S.Agrees s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    IsLatticeOfRank (finrank E (commonLinkX₀Projection γ γ')) (S.pairLattice c c' γ γ') :=
  (isLatticeOfRank_and_pairDiscriminant_le h_agrees h_over h_over' h_cell h_cell').1

/-- Let `γ` and `γ'` be terms over `(c, s, c')` with cell ranks `j` and `j'`, and let `s` agree
(`S.Agrees s`). Then `S.pairDiscriminant c c' γ γ'`, the discriminant of the common lattice of `γ`
and `γ'`, is at least `1`, as this lattice lies in an integral one. -/
lemma one_le_pairDiscriminant (h_agrees : S.Agrees s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    1 ≤ S.pairDiscriminant c c' γ γ' := by
  have h_le : S.pairLattice c c' γ γ' ≤ preimageLattice (Ô E) (S.classCoordX₀ c) :=
    inf_le_left.trans (saturatedLattice_le _ _)
  obtain ⟨V, T, -, hT_int, -, h_disc⟩ :=
    (isLatticeOfRank_pairLattice h_agrees h_over h_over' h_cell
      h_cell').exists_eq_colLattice_sublatticeBasis_mul (S.gram_classCoordX₀ c) h_le
  rw [pairDiscriminant, h_disc]
  exact one_le_mul_of_one_le_of_one_le (one_le_latticeDisc V)
    (one_le_genIndex hT_int.det_mem T.det.isUnit)

omit [HasPrimitiveRoot5040 E] in
lemma pairLattice_comm : S.pairLattice c c' γ γ' = S.pairLattice c c' γ' γ := by
  rw [pairLattice, pairLattice, commonLinkX₀Projection_comm, inf_comm (S.termLattice c c' γ)]

omit [HasPrimitiveRoot5040 E] in
lemma pairDiscriminant_comm : S.pairDiscriminant c c' γ γ' = S.pairDiscriminant c c' γ' γ := by
  rw [pairDiscriminant, pairDiscriminant, commonLinkX₀Projection_comm, pairLattice_comm]

end PoincareMap.BesselSeriesData
