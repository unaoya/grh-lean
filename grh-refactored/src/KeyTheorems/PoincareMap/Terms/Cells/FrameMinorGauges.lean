module

public import KeyTheorems.PoincareMap.Terms.Cells.FrameLinkGrams
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Minor gauges and indices of near frames

The first rows of the matrix of frame products give the leading
minor and the coordinates of shared frame vectors. The column
lattice indices and the absolute norms of minors enter the gauges
used to select the near terms.

## Relation to the literature

Source: new. Part of the selection of near terms in the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

/-!
## Lattice indices, gauges and the selection of counted terms

A term `γ` is taken with two classes `c`, `c'`; its adelic form is
`S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`.
-/

section GaugeDefs

open NumberField Matrix Fin Pointwise

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section

variable (S : BesselSeriesData E 𝔰) {R : Type*} (j : Fin (𝔰.ϱ + 2)) (c : S.Classes)
  (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) (k : S.GFin)

/-! ### Rows of the matrix of products -/

/-- The indices `a < j` of the isotropic vectors `e_a` of the frame.
The name `IndexBelow` referred to the cut at `j` in the isotropic frame. -/
abbrev IsotropicIndexBelow : Type := {a : Fin 𝔰.ϱ // a.val < j}

/-- The rows of `Z` that belong to the isotropic vectors of the frame. -/
abbrev isotropicRows : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) R := Z.submatrix (castSucc (n := 𝔰.ϱ)) id

/-- The first `j` rows of `Z`, completed by rows of the identity matrix.
The name `paddedLeading` referred to filling the remaining rows with identity rows. -/
def paddedLeadingRows [CommRing R] : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  of fun a b ↦ if a.1 < ↑j then Z a b else if a = b then 1 else 0

/-- The matrix `paddedLeadingRows j Z` keeps the first `j` rows of `Z` and completes them by the
remaining rows of the identity matrix. Its determinant is the leading minor `D_j` of `Z`. -/
@[simp]
lemma det_paddedLeadingRows [CommRing R] {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R} :
    (paddedLeadingRows j Z).det = leadingMinor Z j := by
  -- Expanding along the rows of `1` leaves the minor on the indices `a < j`, reindexed by `Fin j`.
  have h_reindex : leadingMinor Z j =
      (Z.submatrix (fun a : {a : Fin (𝔰.ϱ + 1) // a.val < j} ↦ a.val) Subtype.val).det :=
    det_submatrix_equiv_self (castLEquiv j.is_le) (Z.submatrix Subtype.val Subtype.val)
  rw [h_reindex, paddedLeadingRows]
  -- What is left is to match the piecewise rows and the decidability instances.
  convert! Z.det_piecewise_one_eq_submatrix_det {a : Fin (𝔰.ϱ + 1) | a.val < j} <;> aesop

/-! ### Discriminants and indices -/

/-- The middle coordinates of the image of the frame under `γ`: those in `X₀` and along `z`.
The name `frameMiddle` referred to retaining the middle block of rows. -/
abbrev movedFrameMiddleCoords (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) :
    Matrix 𝔰.MiddleIndex (Fin (𝔰.ϱ + 1)) R :=
  (frameImage (R := R) (𝔰 := 𝔰) γ).toRows₂.toRows₁

/-- Among the products of `Λ ∩ A` with the frame of `k`, the index of those that
come from the vectors `e_a` with `a < j`.
The name `isotropicRowsIndex` referred to the index in the lattice of all isotropic rows. -/
def leadingIsotropicRowsIndex : ℕ :=
  submoduleIndex
    (colLattice (Ô E)
      (submatrix ((S.latticeMiddle (𝔸f E)).frameGram k) (fun a : IsotropicIndexBelow j ↦ a.1.castSucc) id)ᴴ)
    (colLattice (Ô E) (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ)

/-- The index of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)`, for the standard lattice `Λ` and the
isotropic space `A`. The name `torsionIndex` referred to the order of the torsion quotient
of the lattice by the two frames. -/
def framePairSaturationIndex : ℕ :=
  submoduleIndex (colLattice (Ô E) (isotropicFramePair k))
    (intVectors (Ô E) 𝔰.BesselIndex ⊓ (colSpan (isotropicFramePair k)).restrictScalars (Ô E))

/-- The absolute norm of the leading minor of order `j` of the matrix of products of the frame with
its image under `γ`, divided by `N ^ (2 r)` at the top rank `j = ϱ + 1`, with `r` the number of
infinite places.
The name `minorNorm` referred to the absolute norm of this minor, with the top-rank normalization. -/
def normalizedLeadingMinorNorm (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) : ℝ :=
  |(Algebra.norm ℚ (leadingMinor (S.frameProducts γ) j) : ℝ)| /
    S.N ^ (2 * (j - 𝔰.ϱ) * numInfPlaces E)

/-- The indices of the subframe made of the first `j` vectors of the frame `(e₁, …, e_ϱ, z)` and its
last vector `z`. For `j = ϱ` and `j = ϱ + 1` the subframe is the whole frame.
The name `subframeIndices` referred to the indices of this subframe. -/
abbrev leadingAndLastFrameIndices (j : Fin (𝔰.ϱ + 2)) : Finset (Fin (𝔰.ϱ + 1)) :=
  {a : Fin (𝔰.ϱ + 1) | a.val < j.val ∨ a = 𝔰.top}

/-- The minor `δ_*(γ)` of `S.frameProducts γ` on the rows and columns `leadingAndLastFrameIndices j`: the
determinant of the products of the subframe made of the first `j` vectors of the frame
`(e₁, …, e_ϱ, z)` and its last vector `z` with the image of this subframe under `γ`.
The name `subframeMinor` referred to the determinant on the chosen subframe. -/
def leadingAndLastMinor (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) : E :=
  ((S.frameProducts γ).submatrix ((↑) : leadingAndLastFrameIndices j → Fin (𝔰.ϱ + 1))
    ((↑) : leadingAndLastFrameIndices j → Fin (𝔰.ϱ + 1))).det

/-- The gauge `𝗀♯ = Nm δ_*(γ) / (i_γ i'_γ N ^ r)` of the term `γ` from `c'` to `c`. Here `Nm` is the
absolute norm, `δ_*(γ) = S.leadingAndLastMinor j γ`, `i_γ` and `i'_γ` are the indices `leadingIsotropicRowsIndex`
at `h_c⁻¹ γ h_c'` and at its inverse, and `r` is the number of infinite places.
The name `minorGauge` referred to the use of this normalized minor as a size of the term. -/
def indexNormalizedBorderedMinorNorm (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ : S.G E) : ℝ :=
  |(Algebra.norm ℚ (S.leadingAndLastMinor j γ) : ℝ)| /
    (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) * S.leadingIsotropicRowsIndex j
      (S.translateByClassReps c c' γ)⁻¹ *
      S.N ^ numInfPlaces E)

/-- The larger of `𝗀♯ = indexNormalizedBorderedMinorNorm` and `termDiscNorm`, the product of the absolute values of
`𝗀(γ) = S.termDisc γ` at the infinite places. The name `maxGauge` described the maximum of the
two quantities used in the bound for a term. -/
def maxMinorGaugeAndDiscNorm (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ : S.G E) : ℝ :=
  max (S.indexNormalizedBorderedMinorNorm j c c' γ) (S.termDiscNorm γ)

/-- The term `γ` is near, and it is the chosen element of its double coset `U⁰_c γ U⁰_c'`. Near
means that some archimedean point `y` and `γ⁻¹ y` both lie in `S.boxedPoints`, the reduced points
of bounded size at every infinite place. The group `U⁰_c = S.classUnipotent₀ c` consists of the
rational `u` in the unipotent group `besselU` that fix every vector of the frame and have
`h_c⁻¹ u h_c` in the principal congruence subgroup `S.principalLevel`. -/
def IsNearRepresentative (c c' : S.Classes) (γ : S.G E) : Prop :=
  S.HasBoxOverlap γ ∧ (DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ c') γ).out = γ

variable {S} in
/-- The reduced Bessel subgroup factor of `s` relative to the chosen coset representative.
The name `residueBlockLabel` referred to its use as the subgroup coordinate of a block. -/
noncomputable def reducedBesselSubgroupFactor (s : S.ResidueGL) : S.reducedImage besselS :=
  (Subgroup.groupEquivQuotientProdSubgroup s).2

/-- Let `p = (c', γ)`, and let `B = S.reducedImage besselS` be the image in the finite group
`S.ResidueGL` of the integral points of the Bessel subgroup `besselS`. The term `γ` from `c'` to `c`
is near and chosen (`IsNearRepresentative`) and has a cell rank (`HasCellRank`). Moreover
`h_c⁻¹ γ h_c'` is integral with reduction `s` (`termsOver`), and `s = r t` for the chosen
representative `r` of the coset `s B`.
The name `IsNearTermAt` referred to the near terms with a fixed Bessel subgroup coordinate. -/
def IsNearCellRepresentativeWithBesselFactor (c : S.Classes) (t : S.reducedImage besselS)
    (p : S.Classes × S.G E) : Prop :=
  (S.IsNearRepresentative c p.1 p.2 ∧ ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j p.2) ∧
    ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 ∧ reducedBesselSubgroupFactor s = t

omit [HasPrimitiveRoot5040 E] in
/-- At the top rank `j = ϱ + 1` all isotropic vectors of the frame are counted, so the index
`leadingIsotropicRowsIndex` is `1`. -/
lemma leadingIsotropicRowsIndex_top : S.leadingIsotropicRowsIndex ⊤ k = 1 :=
  AddSubgroup.relIndex_eq_one.2
    (colLattice_le fun a : Fin 𝔰.ϱ ↦ col_mem_colLattice (⟨a, by simp⟩ : IsotropicIndexBelow ⊤))

end

/-! ### Terms of cell rank `j` -/

section

omit [HasPrimitiveRoot5040 E]

/-- If `γ` has cell rank `j` (`S.HasCellRank j γ`), then `S.normalizedLeadingMinorNorm j γ`, the absolute norm of the
leading minor of order `j` of `S.frameProducts γ` (divided by a power of `N` when `j = ϱ + 1`), is
positive. -/
lemma HasCellRank.normalizedLeadingMinorNorm_pos {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : 0 < S.normalizedLeadingMinorNorm j γ := by
  simp [normalizedLeadingMinorNorm, h.leadingMinor_ne_zero, zero_lt_iff, Nat.Prime.ne_zero]

/-- If `γ` has cell rank `j` for `S`, then so does `γ⁻¹`. That is, `PoincareMap.HasNormOneCommonFrameTail j`
holds, the leading minor `D_j` of `S.frameProducts` is nonzero, and `S.termDisc` is nonzero exactly
when `j = ϱ+1`, for `γ⁻¹` as for `γ`. -/
lemma HasCellRank.inv {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : S.HasCellRank j γ⁻¹ := by
  -- `S.frameProducts γ⁻¹` is the conjugate transpose of `S.frameProducts γ`, so its leading minors
  -- are the conjugates, and `frameDisc`, made of the products of minors with their conjugates, does
  -- not change.
  refine ⟨h.hasNormOneCommonFrameTail.inv, ?_, ?_⟩
  · simpa [leadingMinor, ← conjTranspose_submatrix] using h.leadingMinor_ne_zero
  · simpa [leadingMinor, frameDisc, ← conjTranspose_submatrix, mul_comm] using
      h.lt_iff_termDisc_ne_zero

/-- If `γ` has cell rank `j` (`S.HasCellRank j γ`), then `paddedLeadingRows j (S.frameProducts γ)`, the
first `j` rows of `S.frameProducts γ` completed by identity rows, is invertible: its product with
its inverse is `1`. -/
lemma HasCellRank.paddedLeadingRows_mul_inv {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) :
    paddedLeadingRows j (S.frameProducts γ) * (paddedLeadingRows j (S.frameProducts γ))⁻¹ = 1 := by
  simp [h.leadingMinor_ne_zero]

/-- If the matrix of frame products is invertible, combine the moved frame by the first
`ϱ` columns of its inverse. The resulting columns have identity coordinates along the
dual isotropic vectors `e*_a`. -/
lemma dualIsotropicRows_frameImage_mul_inv_frameProducts
    {S : BesselSeriesData E 𝔰} {γ : S.G E} (h_det : (S.frameProducts γ).det ≠ 0) :
    (frameImage γ.1.1 * (S.frameProducts γ)⁻¹.submatrix id Fin.castSucc).toRows₂.toRows₂ = 1 := by
  have h_inv : (S.frameProducts γ * (S.frameProducts γ)⁻¹).submatrix
      (Fin.castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)) Fin.castSucc = 1 := by
    rw [mul_nonsing_inv _ h_det.isUnit, submatrix_one _ (Fin.castSucc_injective _)]
  simpa [frameGram, splitGram, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply] using h_inv

/-- The standard-frame coordinates of the combination of `γ f` whose coefficients form
column `b` of `(paddedLeadingRows j (S.frameProducts γ))⁻¹`.
The name `sharedFrameCoords` referred to the common frame vectors obtained for `j ≤ b`
when `γ` has cell rank `j`. -/
noncomputable def paddedInverseMovedFrameCoords {S : BesselSeriesData E 𝔰} (j : Fin (𝔰.ϱ + 2)) (γ : S.G E)
    (b : Fin (𝔰.ϱ + 1)) : Fin (𝔰.ϱ + 1) → E :=
  standardFrameCoordsOfMovedFrame γ ((paddedLeadingRows j (S.frameProducts γ))⁻¹.col b)

/-- Let `γ` have cell rank `j`: the flags of the frame `f` and of `γ f` share a vector at each index
from `j` on, and the leading minor `D_j` of the matrix `Z = S.frameProducts γ` of products of `f`
with `γ f` is nonzero. The matrix `paddedLeadingRows j Z` keeps the rows `a < j` of `Z` and has rows of
the identity elsewhere; its determinant is `D_j`, so it is invertible. For `b ≥ j`, the combination
of the columns `frameImage γ` of `γ f` whose coefficients form column `b` of its inverse is
`frameImage 1 *ᵥ paddedInverseMovedFrameCoords j γ b`, so it lies in the span of `f`. -/
lemma HasCellRank.paddedInverseMovedFrameCoords_spec {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {b : Fin (𝔰.ϱ + 1)} (hjb : j.val ≤ b.val) :
    frameImage 1 *ᵥ paddedInverseMovedFrameCoords j γ b =
      frameImage γ.val.val *ᵥ col (paddedLeadingRows j (S.frameProducts γ))⁻¹ b := by
  -- The norm-one pairs occurring from `j` on give `x` equal to the `b`-th basis vector from index
  -- `j` on, such that the combination `x` of `γ f` lies in the span of `f`; this `x` is the `b`-th
  -- column of the inverse.
  obtain ⟨w, x, hx, hwx⟩ : ∃ w x : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x a = col 1 b a) ∧
      frameImage 1 *ᵥ w = frameImage γ.val.val *ᵥ x :=
    exists_frameImage_eq_of_hasNormOneCommonFrameTail h.hasNormOneCommonFrameTail (col 1 b)
  have hZ : S.frameProducts γ *ᵥ x = Pi.single 𝔰.top (-↑S.N * w 𝔰.top) :=
    frameProducts_mulVec_of_frameImage_eq hwx
  have h_col : paddedLeadingRows j (S.frameProducts γ) *ᵥ x = Pi.single b 1 := by
    ext a
    by_cases ha : a.val < j.val
    · -- A row of index `< j ≤ b` is a row of the products, and it is not the last one.
      have ha_top : a ≠ 𝔰.top := Fin.ne_of_val_ne (by simp; lia)
      have hab : a ≠ b := Fin.ne_of_val_ne (by lia)
      calc (paddedLeadingRows j (S.frameProducts γ) *ᵥ x) a = (S.frameProducts γ *ᵥ x) a := by
            simp [paddedLeadingRows, mulVec, dotProduct, ha]
        _ = (Pi.single b 1 : Fin (𝔰.ϱ + 1) → E) a := by simp [hZ, ha_top, hab]
    · -- The rows from `j` on are rows of `1`.
      simp [paddedLeadingRows, mulVec, dotProduct, ha, hx a (not_lt.1 ha), Matrix.one_apply,
        Pi.single_apply]
  -- The padded matrix is invertible, its determinant being a nonzero leading minor.
  have hx_col : col (paddedLeadingRows j (S.frameProducts γ))⁻¹ b = x := by
    simp [← mulVec_single_one, ← h_col, h.leadingMinor_ne_zero]
  have hw_coords : standardFrameCoordsOfMovedFrame γ x = w := by
    funext a
    cases a using Fin.lastCases <;>
      simp [standardFrameCoordsOfMovedFrame, standardFrameCoords, ← hwx, frameImage_one_mulVec, init]
  rw [paddedInverseMovedFrameCoords, hx_col, hw_coords, hwx]

/-- A term has at most one cell rank: if `γ` has the cell ranks `j` and `j'`, then `j = j'`. With
`D_l` the leading minors of `S.frameProducts γ`, cell rank `j` means that norm-one pairs occur from
the index `j` on (`PoincareMap.HasNormOneCommonFrameTail`), `D_j ≠ 0`, and that `𝗀(γ) = |D_{ϱ+1}|² - N² |D_ϱ|²`
is nonzero exactly when `j = ϱ + 1`. -/
lemma HasCellRank.unique {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {j' : Fin (𝔰.ϱ + 2)} (h' : S.HasCellRank j' γ) : j = j' := by
  -- Let `j < j'`. Then `j' ≤ ϱ`, as the top rank is decided by `𝗀 ≠ 0`. The shared vector at the
  -- index `j' - 1` gives a relation between the columns of the leading block of order `j'`, whose
  -- determinant is not zero.
  wlog h_lt : j < j' generalizing j j' with h_symm
  · obtain h_eq | h_gt := (not_lt.1 h_lt).eq_or_lt
    exacts [h_eq.symm, (h_symm h' h h_gt).symm]
  obtain ⟨ζ, -, h_flag⟩ : ∃ ζ : E, ζ * star ζ = 1 ∧
      ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → HasCommonFrameLeadingCoeffsAt γ ζ 1 a := h.hasNormOneCommonFrameTail
  have h_low : j'.val ≤ 𝔰.ϱ := by
    by_contra! h_top
    have hj_high : 𝔰.ϱ < j.val := h.lt_iff_termDisc_ne_zero.2 (h'.lt_iff_termDisc_ne_zero.1 h_top)
    lia
  obtain ⟨i, hi⟩ : ∃ i : Fin (𝔰.ϱ + 1), i.val + 1 = j'.val := ⟨⟨j'.val - 1, by lia⟩, by lia⟩
  have hji : j.val ≤ i.val := by lia
  obtain ⟨x, y, hxy, -, hy_lead, h_above⟩ : HasCommonFrameLeadingCoeffsAt γ ζ 1 i := h_flag i hji
  have hZ : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-↑S.N * x 𝔰.top) :=
    frameProducts_mulVec_of_frameImage_eq hxy
  let y' : Fin j'.val → E := y ∘ castLE j'.is_le
  have hy'_ne : y' ≠ 0 := by
    intro h_zero
    have hy_zero : y i = 0 := congrFun h_zero ⟨i.val, by lia⟩
    simp [hy_lead] at hy_zero
  have h_kernel :
      (S.frameProducts γ).submatrix (castLE j'.is_le) (castLE j'.is_le) *ᵥ y' = 0 := by
    ext a
    have ha_top : castLE j'.is_le a ≠ 𝔰.top := Fin.ne_of_val_ne (by simp; lia)
    -- `y` vanishes outside the first `j'` indices, so the sum extends over all indices.
    have hy_vanish (b : Fin (𝔰.ϱ + 1)) (hb : b ∉ Set.range (castLE j'.is_le)) : y b = 0 := by
      have h_ge : j'.val ≤ b.val := by simpa using hb
      have hib : i < b := by lia
      exact (h_above b hib).2
    calc ((S.frameProducts γ).submatrix (castLE j'.is_le) (castLE j'.is_le) *ᵥ y') a
      _ = (S.frameProducts γ *ᵥ y) (castLE j'.is_le a) :=
        Fintype.sum_of_injective _ (castLE_injective j'.is_le) _ _
          (fun b hb ↦ by rw [hy_vanish b hb, mul_zero]) fun _ ↦ rfl
      _ = 0 := by simp [hZ, ha_top]
  have h_minor : leadingMinor (S.frameProducts γ) j' = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨y', hy'_ne, h_kernel⟩
  exact absurd h_minor h'.leadingMinor_ne_zero

end

end PoincareMap.BesselSeriesData

end GaugeDefs

end
