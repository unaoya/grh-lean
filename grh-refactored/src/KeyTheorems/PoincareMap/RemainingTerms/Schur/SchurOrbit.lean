module

public import KeyTheorems.PoincareMap.RemainingTerms.Schur.FrameOrbit

/-!
# Schur's test for one orbit

A term is a rational point `γ` of the unitary group with
`S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'` integral. Its orbit is the double coset of `γ` under
the groups `PoincareMap.BesselSeriesData.classUnipotent₀` of unipotent elements of level `M = S.M` that fix the
frame. The amplitude majorants of the terms of an orbit are summed by Schur's test: the mean of the
sum of the weights over the orbit is reduced to a sum over a lattice, and then to the integral of a
kernel divided by the covolume of the lattice.

Throughout, `Λ` is the lattice of the class `c`, `A` is the isotropic space spanned by `e₁, …, e_ϱ`,
and `X₀` is the positive definite part of dimension `k`. For a term of cell rank `j`
(`PoincareMap.BesselSeriesData.HasCellRank`) put `i = min ϱ j`. The unit frame at an infinite place is the frame
rescaled by `PoincareMap.BesselSeriesData.basisScale`.

Notions from other files:
* `S.frameProducts γ`: the matrix of products of the frame `e₁, …, e_ϱ, z` with its image by `γ`.
* `S.HasCellRank j γ`: in `γ` a norm-one pair occurs from `j`, its leading minor of order `j` is
  nonzero, and `S.termDisc γ` is nonzero exactly when `j = ϱ + 1`.
* `S.boxCutoffMulInvVolumeRatioPow c' γ i y`: the boxed cutoff of `c'` at `γ⁻¹ y` times the
  product over the places of
  the powers `-(k + i)` of the ratio of volumes `volumeRatio`.
* `S.tailScale`: the number `α = b ^ (k f / 4)`, where `f` is the number of infinite places.

## Main definitions and results

* `PoincareMap.BesselSeriesData.tsum_orbit_le_of_isIntegralTranslateOfFrameModuloIsotropicSpan`: the frames of an orbit lie in at most
  `leadingIsotropicRowsIndex ^ k` cosets of a lattice.
* `PoincareMap.BesselSeriesData.prodScaledVolumeRatioMajorant_spec`: from cosets to the lattice.
* `PoincareMap.BesselSeriesData.tsum_schurIntegral_le`: from the lattice to an integral.
* `PoincareMap.BesselSeriesData.sq_tsum_amplitudeMajorant_doubleCoset_le`,
  `PoincareMap.BesselSeriesData.tsum_amplitudeMajorant_orbit_le`: the test, and its form as a bound by
  `PoincareMap.BesselSeriesData.orbitBound`.

## Relation to the literature

Source: new. The Schur test for one orbit of terms, part of the Poincaré map estimate, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open MeasureTheory Matrix Fintype RealPlace ENNReal Real Pointwise Fin
  DoubleCoset AddSubgroup Finset LinearMap
open NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
  [S.HasLevelAndSizeBounds] {j : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}

variable [HasPrimitiveRoot5040 E]

omit [HasPrimitiveRoot5040 E] in
/-- If `γ` has cell rank `j`, the products of `e₁, …, e_i, z` (`i = min ϱ j`) with their images
form an invertible matrix at every infinite place. -/
lemma HasCellRank.det_subframeBlock_ne_zero (h_rank : S.HasCellRank j γ) (v : InfinitePlace E) :
    (subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det ≠ 0 := by
  have hδ : 0 < ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by
    simpa using h_rank.leadingMinor_ne_zero
  have hκ : 1 ≤ |S.realM v| := one_le_abs_realM v
  have hN : 0 < S.N := S.N_prime.pos
  rw [← norm_pos_iff, h_rank.norm_det_subframeBlock]
  positivity

/-- The rational coefficients of the difference of two frame middle parts along the first
`min ϱ j` isotropic rows. -/
noncomputable def latticeTranslateCoords (γ p₀ p : S.G E) (j : Fin (𝔰.ϱ + 2)) :
    Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E :=
  let x := (movedFrameMiddleCoords p.1.1 - movedFrameMiddleCoords p₀.1.1).toRows₁
  (S.M : E)⁻¹ • (x * leadingIsotropicRowsRightInverse j γ)

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j` (`HasCellRank`), let `ξ` be the first `min ϱ j` isotropic rows of
`frameProducts γ`, and let `p₀`, `p` have the same matrix of products as `γ`. Suppose the middle
parts (`movedFrameMiddleCoords`) of the frames moved by `translateByClassReps c c' p` and
`translateByClassReps c c' p₀` differ row by row by `M` times `Ô`-linear combinations of the rows of
`ξ`, taken as finite adeles (`finAdeleMatrix`). Then `p` is a lattice translate of `p₀`. -/
lemma HasCellRank.latticeTranslateCoords_spec (h_rank : S.HasCellRank j γ) {p₀ p : S.G E}
    (hZ₀ : S.frameProducts p₀ = S.frameProducts γ) (hZ : S.frameProducts p = S.frameProducts γ)
    (h_rows : ∀ r : 𝔰.MiddleIndex,
      (movedFrameMiddleCoords (S.translateByClassReps c c' p) - movedFrameMiddleCoords
        (S.translateByClassReps c c' p₀))ᴴ.col r ∈
        S.ideleM • colLattice (Ô E)
          (finAdeleMatrix ((isotropicRows (S.frameProducts γ)).submatrix (initialIsotropicIndex j)
            id))ᴴ) :
    IsIntegralTranslateOfFrameModuloIsotropicSpan c γ p₀ p (latticeTranslateCoords γ p₀ p j) := by
  -- The rows of `ξ` are independent, so the adelic coefficients `W` come from a rational `l`.
  set ξ : Matrix (Fin (min 𝔰.ϱ j)) (Fin (𝔰.ϱ + 1)) E :=
    (isotropicRows (S.frameProducts γ)).submatrix (initialIsotropicIndex j) id with hξ
  let ξ' := leadingIsotropicRowsRightInverse j γ
  have h_inv : ξ * ξ' = 1 := h_rank.leadingIsotropicRows_mul_rightInverse
  have h_eq : S.frameProducts p = S.frameProducts p₀ := hZ.trans hZ₀.symm
  set x : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (movedFrameMiddleCoords p.1.1 - movedFrameMiddleCoords p₀.1.1).toRows₁ with hx
  rw [movedFrameMiddleCoords_translateByClassReps_sub h_eq, ← colLattice_smul] at h_rows
  obtain ⟨W, hW_int, hW⟩ := exists_isIntMatrix_mul_eq_of_col_mem h_rows
  have h_adelic : S.classCoordX₀ c * finAdeleMatrix x = (S.M : 𝔸f E) • (Wᴴ * finAdeleMatrix ξ) := by
    rw [← conjTranspose_conjTranspose (S.classCoordX₀ c * finAdeleMatrix x), ← hW]
    simp [Units.smul_def, ideleM_val]
  let l := latticeTranslateCoords γ p₀ p j
  have hl : S.classCoordX₀ c * finAdeleMatrix l = Wᴴ := by
    have h_cancel : (((S.M : E)⁻¹ : E) : 𝔸f E) * (S.M : 𝔸f E) = 1 := by
      simpa [Nat.Prime.ne_zero, -Nat.cast_mul] using
        (map_mul (algebraMap E (𝔸f E)) (S.M : E)⁻¹ S.M).symm
    change S.classCoordX₀ c * finAdeleMatrix ((S.M : E)⁻¹ • (x * ξ')) = Wᴴ
    rw [finAdeleMatrix_smul, finAdeleMatrix_mul, Matrix.mul_smul, ← Matrix.mul_assoc, h_adelic,
      Matrix.smul_mul, Matrix.mul_assoc, ← finAdeleMatrix_mul, h_inv, smul_smul, h_cancel]
    simp
  have h_rational : x = S.M • (l * ξ) := by
    -- `classCoordX₀ c` has a left inverse, so it is enough to compare coordinates.
    have h_coords : S.classCoordX₀ c * finAdeleMatrix x =
        S.classCoordX₀ c * finAdeleMatrix ((S.M : E) • (l * ξ)) := by
      simp [h_adelic, finAdeleMatrix_smul, ← Matrix.mul_assoc, hl]
    rw [← Nat.cast_smul_eq_nsmul E]
    exact Matrix.map_injective (algebraMap E (𝔸f E)).injective
      (mul_right_injective_of_inv _ _ (gram_classCoordX₀ c) h_coords)
  change IsIntegralTranslateOfFrameModuloIsotropicSpan c γ p₀ p l
  refine ⟨by simpa only [hl] using hW_int.conjTranspose, ?_⟩
  rw [← hξ, ← h_rational]
  ext (⟨i | i⟩ | i) b
  · simp [hx]
  · simpa [frameGram, splitGram, middleGram, mul_apply, S.N_prime.ne_zero] using
      congrFun₂ h_eq 𝔰.top b
  · simpa [frameGram, mul_apply, Matrix.one_apply] using congrFun₂ h_eq i.castSucc b

omit [S.HasLevelAndSizeBounds] in
/-- Let `γ` have cell rank `j` and lie over the block `(c, s, c')`, let `Λ` be the lattice of the
class `c` and `A` the span of the isotropic vectors `e_a` of the frame. A term `p` is a lattice
translate of `p₀` by `l` if `l` has columns in `Λ ∩ X₀` and, modulo `A`, the frame of `p` is that of
`p₀` moved in `X₀` by `M l` times the first `min ϱ j` rows of products of `γ`. If the sum of `w` is
at most `bound` over every subset `B` of the orbit of `γ` that consists of translates of one of its
points, then the sum over the orbit is at most `leadingIsotropicRowsIndex ^ k * bound`, as the orbit falls
into at most `leadingIsotropicRowsIndex ^ k` such sets. -/
lemma tsum_orbit_le_of_isIntegralTranslateOfFrameModuloIsotropicSpan
    (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (w : S.G E → ℝ≥0∞) (bound : ℝ≥0∞)
    (h_coset : ∀ B : Set (S.G E), B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c') →
      ∀ p₀ ∈ B, ∀ l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E,
        (∀ p ∈ B, IsIntegralTranslateOfFrameModuloIsotropicSpan c γ p₀ p (l p)) →
          ∑' p : B, w p ≤ bound) :
    ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'), w p ≤
      .ofReal (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) ^ 𝔰.k) * bound := by
  classical
  -- The middle parts of the frames differ by `k` rows in a basis of `Λ ∩ X₀`. These rows lie in `M`
  -- times the larger lattice in the definition of `leadingIsotropicRowsIndex`; colour them modulo `M`
  -- times the smaller one. `a` is a basis of `Λ ∩ X₀`, and `Q` is an integral left inverse of its
  -- coordinates.
  obtain ⟨rows, -, hr⟩ := ValuationPairOps.exists_fullOrder 𝔰.MiddleIndex
  obtain ⟨cols, hn, hc⟩ := ValuationPairOps.exists_fullOrder 𝔰.κ
  let split := ValuationPairOps.finAdele (E := E)
  let X := S.classCoordX₀ c
  let J : Matrix 𝔰.κ 𝔰.MiddleIndex (𝔸f E) := Xᴴ * S.latticeMiddle (𝔸f E)
  have hJ : J * X = 1 := gram_classCoordX₀ c
  let a := split.primitiveMultiplier rows cols hr hc hn X J hJ
  let Q := split.primitiveLeftInverse rows cols X
  obtain ⟨-, ha : IsIntMatrix (Ô E) (X * a.val), hQ : IsIntMatrix (Ô E) Q,
    hQa : Q * (S.classCoordX₀ c * a.val) = 1⟩ :=
    split.primitiveMultiplier_leftInverse_spec rows cols hr hc hn X J hJ
  -- `D p` is the change of the middle part of the frame from `γ` to `p`, and `Z` is the matrix of
  -- products of `γ` in the basis of the lattice.
  let D (p : S.G E) : Matrix 𝔰.MiddleIndex (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
    movedFrameMiddleCoords (S.translateByClassReps c c' p) - movedFrameMiddleCoords (S.translateByClassReps c c' γ)
  let Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
    (S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)
  let latticeBelow : Submodule (Ô E) (Fin (𝔰.ϱ + 1) → 𝔸f E) :=
    colLattice (Ô E) (Z.submatrix (fun b : IsotropicIndexBelow j ↦ b.1.castSucc) _root_.id)ᴴ
  have h_index : relIndex (S.ideleM • latticeBelow.toAddSubgroup)
      (S.ideleM • (colLattice (Ô E) (isotropicRows Z)ᴴ).toAddSubgroup) ≠ 0 :=
    ((relIndex_pointwise_smul S.ideleM ..).trans_gt (leadingIsotropicRowsIndex_pos h_over h_rank)).ne'
  have h_mem_all (p : S.G E) (hp : p ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'))
      (i : 𝔰.κ) : (Q * D p)ᴴ.col i ∈ S.ideleM • colLattice (Ô E) (isotropicRows Z)ᴴ :=
    col_conjTranspose_mul_mem hQ (col_movedFrameMiddleCoords_sub_mem hp) i
  have h_card : card 𝔰.κ = 𝔰.k := by simp
  rw [leadingIsotropicRowsIndex, submoduleIndex, ← relIndex_pointwise_smul S.ideleM, ← h_card]
  refine tsum_le_relIndex_pow_mul (fun p ↦ (Q * D p)ᴴ.col) h_index h_mem_all w bound
    fun B hB p₀ hp₀ h_colour ↦ ?_
  have hZ {p : S.G E} (hp : p ∈ B) : S.frameProducts p = S.frameProducts γ :=
    frameProducts_eq_of_mem_doubleCoset (hB hp)
  have h_basis {p : S.G E} (hp : p ∈ B) : S.classCoordX₀ c * a.1 * (Q * D p) = D p := by
    have hQ_inv : Q * S.classCoordX₀ c = (a⁻¹).1 :=
      (Units.inv_eq_of_mul_eq_one_left (by rw [Matrix.mul_assoc, hQa])).symm
    simp [D, movedFrameMiddleCoords_translateByClassReps_sub (hZ hp), ← Matrix.mul_assoc Q, hQ_inv,
      Matrix.mul_assoc,
      ← Matrix.mul_assoc a.1]
  have h_rows_le : latticeBelow ≤ colLattice (Ô E)
    ((isotropicRows Z).submatrix (initialIsotropicIndex j) _root_.id)ᴴ :=
    colLattice_le fun ⟨b, hb⟩ ↦ col_mem_colLattice (⟨b, lt_min b.2 hb⟩ : Fin (min 𝔰.ϱ j))
  -- Two terms of one colour differ by `M` times the smaller lattice, so are lattice translates.
  have h_translate (p : S.G E) (hp : p ∈ B) :
      IsIntegralTranslateOfFrameModuloIsotropicSpan c γ p₀ p (latticeTranslateCoords γ p₀ p j) := by
    refine h_rank.latticeTranslateCoords_spec (c' := c') (hZ hp₀) (hZ hp) fun r ↦ ?_
    have h_diff : movedFrameMiddleCoords (S.translateByClassReps c c' p) - movedFrameMiddleCoords
      (S.translateByClassReps c c' p₀) =
        S.classCoordX₀ c * a.1 * (Q * D p - Q * D p₀) := by
      rw [Matrix.mul_sub, h_basis hp, h_basis hp₀, sub_sub_sub_cancel_right]
    have h_mem (i : 𝔰.κ) : (Q * D p - Q * D p₀)ᴴ.col i ∈
        S.ideleM • colLattice (Ô E) ((isotropicRows Z).submatrix (initialIsotropicIndex j)
          _root_.id)ᴴ := by
      rw [conjTranspose_sub]
      exact Set.smul_set_mono h_rows_le (h_colour p hp p₀ hp₀ i)
    rw [h_diff]
    simpa [Z, frameGram_translateByClassReps] using! col_conjTranspose_mul_mem ha h_mem r
  exact h_coset B hB p₀ hp₀ (fun p ↦ latticeTranslateCoords γ p₀ p j) h_translate

/-- Let the terms of `B` lie in the orbit of `γ` and be lattice translates of `p₀` with parameters
`l`. The frames of the terms with one lattice point `q` differ by vectors of the isotropic space. So
by packing, for `γ` over the block `(c, s, c')` and any exponent `i`, the sum of their weights
`boxCutoffMulInvVolumeRatioPow` at `y` is at most `tailScale` times a common bound `C` for the
products over the places of the powers `-(k + i)` of the ratios of the volumes (`volumeRatio`). -/
lemma tsum_boxCutoffMulInvVolumeRatioPow_fibre_le {B : Set (S.G E)}
    (hB : B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) {p₀ : S.G E}
    {l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hl : ∀ p ∈ B, IsIntegralTranslateOfFrameModuloIsotropicSpan c γ p₀ p (l p))
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (h_over : γ ∈ S.termsOver c s c')
    (q : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E) {i : ℕ} {C : ℝ≥0∞}
    (hC : ∀ p ∈ B, l p = q →
      ∏ v : NumberField.InfinitePlace E,
        ENNReal.ofReal ((volumeRatio (S.ratToInf p v) (y v))⁻¹ ^ (𝔰.k + i)) ≤ C) :
    ∑' p : {p ∈ B | l p = q}, S.boxCutoffMulInvVolumeRatioPow c' p i y ≤
      .ofReal S.tailScale * C := by
  have h_term (p : {p ∈ B | l p = q}) (_ : S.boxCutoffMulInvVolumeRatioPow c' p i y ≠ 0) :
      S.boxCutoffMulInvVolumeRatioPow c' p i y ≤ S.classCutoff c' ((S.ratToInf p)⁻¹ * y) * C := by
    obtain ⟨p, hp_mem, hp_point⟩ := p
    grw [boxCutoffMulInvVolumeRatioPow, boxCutoff, Set.indicator_le_self .., hC p hp_mem hp_point]
  have h_box (p : {p ∈ B | l p = q}) (hp : S.boxCutoffMulInvVolumeRatioPow c' p i y ≠ 0) :
      (S.ratToInf p)⁻¹ * y ∈ S.boxedPoints :=
    Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hp)
  -- `V` is the space of `n`-tuples of vectors of the isotropic space, seen from `y`.
  let V : Submodule ℝ (NumberField.InfinitePlace E → Fin 𝔰.n → EuclideanSpace ℂ 𝔰.BesselIndex) :=
    (piMap fun v ↦ Fintype.linearCombination ℂ (fun a : Fin 𝔰.ϱ ↦ frameVector (y v) a.castSucc)
      |>.restrictScalars ℝ |>.compLeft (Fin 𝔰.n)).range
  -- `10 ^ 5 * n ^ 9 * numInfPlaces E` is the exponent of `b` up to which `pow_le_tailScale` bounds
  -- by `S.tailScale`.
  have h_dim : 6 * 𝔰.n ^ 2 * Module.finrank ℝ V ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E := by
    grw [finrank_range_le]
    simp [Module.finrank_pi_fintype]
    lia
  have h_differ (p : {p ∈ B | l p = q}) (_ : S.boxCutoffMulInvVolumeRatioPow c' p i y ≠ 0)
      (p₁ : {p ∈ B | l p = q})
      (_ : S.boxCutoffMulInvVolumeRatioPow c' p₁ i y ≠ 0) :
      (fun v ↦ frameVector ((S.ratToInf p v)⁻¹ * y v)) -
        (fun v ↦ frameVector ((S.ratToInf p₁ v)⁻¹ * y v)) ∈ V := by
    obtain ⟨p, hp_mem, hp_point⟩ := p
    obtain ⟨p₁, hp₁_mem, hp₁_point⟩ := p₁
    obtain ⟨-, hp_eq⟩ := hl p hp_mem
    obtain ⟨-, hp₁_eq⟩ := hl p₁ hp₁_mem
    have h_rows : (frameImage p.1.1).toRows₂ = (frameImage p₁.1.1).toRows₂ := by
      rw [hp_eq, hp₁_eq, hp_point, hp₁_point]
    exact ⟨_, funext₂ fun v _ ↦ (frameVector_sub_eq_sum h_rows ..).symm⟩
  have h_lie (p : {p ∈ B | l p = q}) (_ : S.boxCutoffMulInvVolumeRatioPow c' p i y ≠ 0) :
      p.1 ∈ S.termsOver c s c' :=
    termsOver.of_mem_doubleCoset (hB p.2.1) h_over
  have h_size (p : {p ∈ B | l p = q}) (hp : S.boxCutoffMulInvVolumeRatioPow c' p i y ≠ 0)
      (v : NumberField.InfinitePlace E) :
      besselLength (((S.ratToInf p)⁻¹ * y) v) ≤ S.b ^ (6 * 𝔰.n + 2) * 1 :=
    (inCut_of_mem_boxedPoints (h_box p hp) v).trans_eq (mul_one _).symm
  refine (tsum_le_of_le_classCutoff_mul le_rfl (fun _ ↦ Subtype.ext) h_lie h_size h_term
    h_differ).trans ?_
  grw [one_pow, mul_one, ← pow_mul, pow_le_tailScale h_dim]

/-- Evaluate `volumeRatioMajorant` at the scaled coordinate `(S.levelDivIsotropicFrameScaleDiagonal j v)ᴴ * of A`.
The former name `schurLocalMajorant` referred to this local factor in Schur's test. -/
noncomputable def scaledVolumeRatioMajorantAtPlace (j : Fin (𝔰.ϱ + 2))
    (γ : S.G E) (v : InfinitePlace E)
    (g₀ : 𝔰.G₁) (ω : Matrix 𝔰.BesselIndex (Fin (min 𝔰.ϱ j + 1)) ℂ)
    (L : Matrix (Fin (min 𝔰.ϱ j + 1)) (Fin (min 𝔰.ϱ j + 1)) ℂ)
    (A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) : ℝ≥0∞ :=
  volumeRatioMajorant (min_le_left 𝔰.ϱ j) g₀ (realFrameGram (S.ratToInf γ v)) ω L
    ((S.levelDivIsotropicFrameScaleDiagonal j v)ᴴ * of A)

omit [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] in
/-- For a frame in the cut box at `v` and a nonzero subframe determinant, the local Schur
majorant is measurable and has integral at most `volumeRatioMajorantIntegralBoundAtPlace j γ v`.
It dominates the inverse
power of the volume ratio for frames related by a rescaled shift. -/
lemma scaledVolumeRatioMajorantAtPlace_spec_of_mem_frameBox (v : InfinitePlace E) {y_v g₀ : 𝔰.G₁}
    (h_box : y_v ∈ frameBox S.frameBoxRadius) (h_cut : InCut y_v S.b)
    (h_block : (subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det ≠ 0)
    (hg₀_gram : realFrameGram g₀ = realFrameGram (S.ratToInf γ v))
    (hg₀_pair : HasNormOneCommonFrameTail j g₀)
    {ω : Matrix 𝔰.BesselIndex (Fin (min 𝔰.ϱ j + 1)) ℂ}
    {L : Matrix (Fin (min 𝔰.ϱ j + 1)) (Fin (min 𝔰.ϱ j + 1)) ℂ}
    (h_tri : HasLowerTriangularSubframePairing (min_le_left 𝔰.ϱ j) y_v
      (realFrameGram (S.ratToInf γ v)) ω L) :
    let φ := scaledVolumeRatioMajorantAtPlace j γ v g₀ ω L
    Measurable φ ∧
      ∫⁻ A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ, φ A ≤
        .ofReal (S.volumeRatioMajorantIntegralBoundAtPlace j γ v) ∧
      ∀ (g : 𝔰.G₁) (A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ),
        realFrameGram g = realFrameGram (S.ratToInf γ v) → HasNormOneCommonFrameTail j g →
        frameX₀Part g = frameX₀Part g₀ + ((S.levelDivIsotropicFrameScaleDiagonal j v)ᴴ * of A)ᴴ *
          (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j) id →
        .ofReal ((volumeRatio g y_v)⁻¹ ^ (𝔰.k + min 𝔰.ϱ j)) ≤ φ A := by
  have h_seven : 7 ≤ 𝔰.k := by
    have h_base : 2 ^ 9 ≤ (2 * 𝔰.ϱ + 2) ^ 9 := Nat.pow_le_pow_left (by lia) 9
    grind [S.pow_le_k]
  obtain ⟨h_meas, h_int, h_le⟩ := volumeRatioMajorant_spec (min_le_left 𝔰.ϱ j)
    h_box h_cut j.is_le (hij := rfl) h_seven hg₀_gram hg₀_pair h_block h_tri
  have h_cont : Continuous
      (fun A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ ↦
        (S.levelDivIsotropicFrameScaleDiagonal j v)ᴴ * of A) := by
    have h_of : Continuous fun A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ ↦ of A := continuous_id
    fun_prop
  refine ⟨h_meas.comp h_cont.measurable, ?_,
    fun g A hg_gram hg_pair hg_part ↦ h_le g _ hg_gram hg_pair ?_⟩
  · -- The change of variables contributes the Jacobian in the local integral bound.
    have h_det : (S.levelDivIsotropicFrameScaleDiagonal j v)ᴴ.det ≠ 0 := by
      simp [levelDivIsotropicFrameScaleDiagonal, basisScale, prod_eq_zero_iff, Nat.Prime.ne_zero]
    have h_card : card 𝔰.κ = 𝔰.k := by simp
    have h_change := lintegral_comp_mul_add h_det 0 h_meas
    simp only [add_zero] at h_change
    refine h_change.trans_le ?_
    grw [h_int, det_conjTranspose, norm_star, h_card,
      volumeRatioMajorantIntegralBoundAtPlace, ofReal_mul (by positivity)]
  · rw [hg_part, Matrix.add_mul, Matrix.mul_assoc, mul_inclMatrix ((isotropicRows _).submatrix _ _)]
    congr 2
    ext a b
    simp

omit [HasPrimitiveRoot5040 E] in
/-- A boxed family and the rational cell rank furnish the hypotheses of the Schur majorant
estimate at each infinite place. -/
lemma HasCellRank.scaledVolumeRatioMajorantAtPlace_spec (h_rank : S.HasCellRank j γ)
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.boxedPoints) (v : InfinitePlace E) {g₀ : 𝔰.G₁}
    (hg₀_gram : realFrameGram g₀ = realFrameGram (S.ratToInf γ v))
    (hg₀_pair : HasNormOneCommonFrameTail j g₀)
    {ω : Matrix 𝔰.BesselIndex (Fin (min 𝔰.ϱ j + 1)) ℂ}
    {L : Matrix (Fin (min 𝔰.ϱ j + 1)) (Fin (min 𝔰.ϱ j + 1)) ℂ}
    (h_tri : HasLowerTriangularSubframePairing (min_le_left 𝔰.ϱ j) (y v)
      (realFrameGram (S.ratToInf γ v)) ω L) :
    let φ := scaledVolumeRatioMajorantAtPlace j γ v g₀ ω L
    Measurable φ ∧
      ∫⁻ A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ, φ A ≤
        .ofReal (S.volumeRatioMajorantIntegralBoundAtPlace j γ v) ∧
      ∀ (g : 𝔰.G₁) (A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ),
        realFrameGram g = realFrameGram (S.ratToInf γ v) → HasNormOneCommonFrameTail j g →
        frameX₀Part g = frameX₀Part g₀ + ((S.levelDivIsotropicFrameScaleDiagonal j v)ᴴ * of A)ᴴ *
          (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j) id →
        .ofReal ((volumeRatio g (y v))⁻¹ ^ (𝔰.k + min 𝔰.ϱ j)) ≤ φ A :=
  scaledVolumeRatioMajorantAtPlace_spec_of_mem_frameBox v (mem_frameBox_of_mem_boxedPoints hy v)
    (inCut_of_mem_boxedPoints hy v) (h_rank.det_subframeBlock_ne_zero v) hg₀_gram hg₀_pair h_tri

/-- The product over infinite places `v` of
`scaledVolumeRatioMajorantAtPlace j γ v ((u v)⁻¹ * S.ratToInf p₀ v) (ω v) (L v) (x v)`.
The former name `schurProductMajorant` referred to this product in the global Schur estimate. -/
noncomputable def prodScaledVolumeRatioMajorant (j : Fin (𝔰.ϱ + 2)) (γ p₀ : S.G E)
    (u : InfinitePlace E → 𝔰.G₁)
    (ω : InfinitePlace E → Matrix 𝔰.BesselIndex (Fin (min 𝔰.ϱ j + 1)) ℂ)
    (L : InfinitePlace E → Matrix (Fin (min 𝔰.ϱ j + 1)) (Fin (min 𝔰.ϱ j + 1)) ℂ)
    (x : InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) : ℝ≥0∞ :=
  ∏ v, scaledVolumeRatioMajorantAtPlace j γ v ((u v)⁻¹ * S.ratToInf p₀ v) (ω v) (L v) (x v)

/-- **From cosets to a lattice.** Let `γ` be a term of cell rank `j` over the block `(c, s, c')`,
let `i = min ϱ j` and let `Λ` be the lattice of `c`. Let `B` be a set of terms of the orbit of `γ`,
each a lattice translate of `p₀ ∈ B`: the matrix `l p` has columns in `Λ ∩ X₀` and, modulo the
isotropic space, the frame of `p` is that of `p₀` moved in `X₀` by `M * l p` times the first `i`
rows of products of `γ`. Let `u v` be unipotent and fix the frame at every place `v`, and let `y` be
boxed. The product `φ = prodScaledVolumeRatioMajorant j γ p₀ u ω L` is measurable and has integral
at most the product of the local bounds `volumeRatioMajorantIntegralBoundAtPlace j γ v`.
For every `x` the sum
over `B` of the weights `boxCutoffMulInvVolumeRatioPow` at `u * eichlerShift j x * y` is at most
`S.tailScale` times
the sum of `φ` over the translate by `x` of the lattice `(Λ ∩ X₀) ^ i` (`columnLattice`). -/
lemma prodScaledVolumeRatioMajorant_spec {B : Set (S.G E)}
    (hB : B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) {p₀ : S.G E}
    (hp₀ : p₀ ∈ B) {l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hl : ∀ p ∈ B, IsIntegralTranslateOfFrameModuloIsotropicSpan c γ p₀ p (l p))
    {u y : NumberField.InfinitePlace E → 𝔰.G₁}
    (hu : ∀ v : NumberField.InfinitePlace E, u v ∈ besselU0)
    (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ) (hy : y ∈ S.boxedPoints)
    {ω : InfinitePlace E → Matrix 𝔰.BesselIndex (Fin (min 𝔰.ϱ j + 1)) ℂ}
    {L : InfinitePlace E → Matrix (Fin (min 𝔰.ϱ j + 1)) (Fin (min 𝔰.ϱ j + 1)) ℂ}
    (h_tri : ∀ v, HasLowerTriangularSubframePairing (min_le_left 𝔰.ϱ j) (y v)
      (realFrameGram (S.ratToInf γ v))
      (ω v) (L v)) :
    let φ := prodScaledVolumeRatioMajorant j γ p₀ u ω L
    Measurable φ ∧
      ∫⁻ x : NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ, φ x ≤
        ∏ v : NumberField.InfinitePlace E, .ofReal (S.volumeRatioMajorantIntegralBoundAtPlace j γ v) ∧
      ∀ x : NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ,
        ∑' p : B, S.boxCutoffMulInvVolumeRatioPow c' p (min 𝔰.ϱ j) (u * S.eichlerShift j x * y) ≤
          .ofReal S.tailScale * ∑' w : S.columnLattice (Fin (min 𝔰.ϱ j)) c, φ (w +ᵥ x) := by
  -- `φ` is the product of the kernels at the places for the base point `u⁻¹ p₀`. The terms with one
  -- lattice point are then summed by packing.
  have hZ {p : S.G E} (hp : p ∈ B) : S.frameProducts p = S.frameProducts γ :=
    frameProducts_eq_of_mem_doubleCoset (hB hp)
  have h_pair {p : S.G E} (hp : p ∈ B) (v : InfinitePlace E) {g : 𝔰.G₁} (hg : g ∈ besselU0) :
      HasNormOneCommonFrameTail j (g⁻¹ * S.ratToInf p v) :=
    ((h_rank.of_mem_doubleCoset (hB hp)).hasNormOneCommonFrameTail.ratToInf v).besselU_mul
      (inv_mem hg.1)
  let φ₀ (v : InfinitePlace E) :=
    scaledVolumeRatioMajorantAtPlace j γ v ((u v)⁻¹ * S.ratToInf p₀ v) (ω v) (L v)
  have h_local (v : InfinitePlace E) := h_rank.scaledVolumeRatioMajorantAtPlace_spec hy v
    (realFrameGram_inv_mul_ratToInf (hu v) (hZ hp₀)) (h_pair hp₀ v (hu v)) (h_tri v)
  have hφ₀_meas (v : InfinitePlace E) : Measurable (φ₀ v) := (h_local v).1
  dsimp only [prodScaledVolumeRatioMajorant]
  refine ⟨Finset.measurable_prod _ fun v _ ↦ (hφ₀_meas v).comp (measurable_pi_apply v),
    ?_, fun x ↦ ?_⟩
  · rw [volume_pi, lintegral_pi_prod _ hφ₀_meas]
    exact Finset.prod_le_prod fun v _ ↦ (h_local v).2.1
  -- The kernel at the shifted lattice point of `p` bounds the ratio of the volumes of `p`.
  have h_ratio {p : S.G E} (hp : p ∈ B) (v : InfinitePlace E) :
      .ofReal ((volumeRatio (S.ratToInf p v) (u v * S.eichlerShift j x v * y v))⁻¹ ^
          (𝔰.k + min 𝔰.ϱ j)) ≤ φ₀ v ((conjColumnsAtInfinity E 𝔰 _ (l p) + x) v) := by
    have h_shift : u v * S.eichlerShift j x v ∈ besselU0 := mul_mem (hu v) (eichlerShift_mem x v)
    rw [volumeRatio_mul_left _ h_shift]
    exact (h_local v).2.2 _ _ (realFrameGram_inv_mul_ratToInf h_shift (hZ hp)) (h_pair hp v h_shift)
      (frameX₀Part_eichlerShift_inv_mul (hZ hp) (hZ hp₀) (hl p hp) v (hu v) x)
  -- Sort the terms by their lattice point and sum each fibre by packing.
  let point (p : B) : S.columnLattice (Fin (min 𝔰.ϱ j)) c :=
    ⟨conjColumnsAtInfinity E 𝔰 _ (l p), mem_columnLattice.2 ⟨l p, (hl p p.2).1, rfl⟩⟩
  rw [← ENNReal.tsum_fiberwise _ point, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ⟨_, q, hq_int, rfl⟩ ↦ ?_
  let f (p : point ⁻¹' {⟨conjColumnsAtInfinity E 𝔰 _ q, ⟨q, hq_int, rfl⟩⟩}) : {p ∈ B | l p = q} :=
    ⟨p.1, p.1.2, conjColumnsAtInfinity_injective (congrArg Subtype.val p.2)⟩
  have hf : Function.Injective f := fun _ _ h_eq ↦
    Subtype.ext (Subtype.ext (congrArg Subtype.val h_eq :))
  refine (tsum_comp_le_tsum_of_injective (f := f) hf
    fun r ↦ S.boxCutoffMulInvVolumeRatioPow c' r (min 𝔰.ϱ j) (u * S.eichlerShift j x * y)).trans ?_
  refine tsum_boxCutoffMulInvVolumeRatioPow_fibre_le hB hl h_over q fun p hp hq ↦ ?_
  subst hq
  exact Finset.prod_le_prod fun v _ ↦ h_ratio hp v

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- The matrix `levelDivIsotropicFrameScaleDiagonal j v` is diagonal with entries
`M / basisScale v (e_l)` for `l < i`. The
absolute value of its determinant is `(M √N) ^ i / |realM v| ^ ∑_{a < j} (ϱ - a)`, where
`i = min ϱ j`, `M = S.M` is the level, `N = S.N` is the number with `h(z, z) = -N`, and `S.realM v`
is the ratio of consecutive scales `basisScale` of the isotropic vectors. -/
lemma norm_det_levelDivIsotropicFrameScaleDiagonal (v : NumberField.InfinitePlace E) :
    ‖(S.levelDivIsotropicFrameScaleDiagonal j v).det‖ =
      (S.M * √S.N) ^ min 𝔰.ϱ j / |S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a) := by
  -- The index `ϱ`, if it is below `j`, contributes `0` to the exponent.
  have h_exp : ∑ l : Fin (min 𝔰.ϱ j), (𝔰.ϱ - l) = ∑ a : Fin j, (𝔰.ϱ - a) := by
    refine sum_of_injective (castLE (min_le_right 𝔰.ϱ j)) (castLE_injective _) _ _
      (fun a ha ↦ ?_) fun _ ↦ rfl
    by_contra h_ne
    have ha_lt : a.val < min 𝔰.ϱ j := by lia
    exact ha ⟨⟨a, ha_lt⟩, rfl⟩
  have h_entry (l : Fin (min 𝔰.ϱ j)) :
      ‖(S.M / S.basisScale v (.inl (initialIsotropicIndex j l)) : ℂ)‖ =
        S.M * √S.N / |S.realM v| ^ (𝔰.ϱ - l) := by
    simp [basisScale, abs_of_nonneg, div_div_eq_mul_div, -Nat.cast_mul]
  rw [levelDivIsotropicFrameScaleDiagonal, det_diagonal, norm_prod, ← h_exp]
  simp only [h_entry]
  simp [prod_pow_eq_pow_sum, -Nat.cast_mul]

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j ≥ 1`, let `i = min ϱ j`, and let `δ` be the image of the leading minor
of order `j` of `S.frameProducts γ` under the chosen embedding `Φ v` at the place `v`. The number
`volumeRatioMajorantIntegralBoundAtPlace j γ v` bounds the integral of the local majorant over
`X₀ ^ i` at `v`. It
is at most `((2 ρ²) ^ (i + 1) N ^ j / |δ|) ^ i` times the main factor
`((b ^ 13 / M²) ^ i N ^ (j - ϱ) / |δ|) ^ k`. Here `ρ = frameBoxRadius = b ^ (37 n)`, and the
truncated difference `j - ϱ` is `1` at the top rank `j = ϱ + 1` and `0` below. -/
lemma volumeRatioMajorantIntegralBoundAtPlace_le (h_rank : S.HasCellRank j γ) (hj : j ≠ 0)
    (v : NumberField.InfinitePlace E) :
    S.volumeRatioMajorantIntegralBoundAtPlace j γ v ≤
      ((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1 /
          ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ min 𝔰.ϱ j *
        ((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ) /
          ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ 𝔰.k := by
  have hb : 2 ≤ S.b := two_le_b
  have hM : 2 ≤ S.M := two_le_M
  have hN : 0 < S.N := S.N_prime.pos
  have hδ : 0 < ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by
    simpa using h_rank.leadingMinor_ne_zero
  rw [volumeRatioMajorantIntegralBoundAtPlace, h_rank.norm_det_subframeBlock,
    norm_det_levelDivIsotropicFrameScaleDiagonal]
  set δ : ℝ := ‖Φ v (leadingMinor (S.frameProducts γ) j)‖
  set θ : ℝ := S.b ^ (6 * 𝔰.n + 2) with hθ
  set w : ℝ := |S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a)
  set i : ℕ := min 𝔰.ϱ j with hi
  have hw : 1 ≤ w := one_le_pow₀ (one_le_abs_realM v)
  have h_extra : j - i = j - 𝔰.ϱ := by lia
  -- The last column: `2 ^ (i + 1) θ ^ (2 (j - i)) ≤ b ^ (13 i)`, as `i ≥ 1`, and `i = ϱ` is
  -- large if `j > i`: then `2 ^ (i + 1) ≤ b ^ (i - 17)`, as `2 ^ 2 ≤ b`.
  have h_last : 2 ^ (i + 1) * θ ^ (2 * (j - 𝔰.ϱ)) ≤ (S.b ^ 13) ^ i := by
    have h_four : 2 ^ 2 ≤ S.b := by linarith [S.thousand_le_b]
    have h_exp : i - 17 * (j - 𝔰.ϱ) + (6 * 𝔰.n + 2) * (2 * (j - 𝔰.ϱ)) ≤ 13 * i := by
      obtain h_zero | h_one : j - 𝔰.ϱ = 0 ∨ j - 𝔰.ϱ = 1 := by lia
      · grind
      · grind [S.ten_pow_five_le_varrho]
    have h_two : i + 1 ≤ 2 * (i - 17 * (j - 𝔰.ϱ)) := by
      grind [S.ten_pow_five_le_varrho, val_ne_zero_iff.2 hj]
    calc 2 ^ (i + 1) * θ ^ (2 * (j - 𝔰.ϱ))
        ≤ (2 ^ 2) ^ (i - 17 * (j - 𝔰.ϱ)) * θ ^ (2 * (j - 𝔰.ϱ)) := by
          grw [pow_le_pow_right₀ one_le_two h_two, pow_mul 2]
      _ ≤ S.b ^ (i - 17 * (j - 𝔰.ϱ)) * θ ^ (2 * (j - 𝔰.ϱ)) := by gcongr
      _ = S.b ^ (i - 17 * (j - 𝔰.ϱ) + (6 * 𝔰.n + 2) * (2 * (j - 𝔰.ϱ))) := by
          rw [hθ, ← pow_mul, ← pow_add]
      _ ≤ (S.b ^ 13) ^ i := by grw [← pow_mul, pow_le_pow_right₀ S.one_le_b h_exp]
  -- The power `w` of `|realM v|` from the scales of the unit frame cancels in the `k`-th power and
  -- is dropped in the `i`-th power.
  have h_power : (S.N : ℝ) ^ j.1 = S.N ^ (j - 𝔰.ϱ) * S.N ^ i := by
    rw [← pow_add, ← h_extra, Nat.sub_add_cancel (min_le_right _ _)]
  have h_jacobian : ((S.M * √S.N) ^ i / w)⁻¹ ^ 2 = w ^ 2 / ((S.M ^ 2) ^ i * S.N ^ i) := by
    rw [inv_div, div_pow, pow_right_comm _ i 2, mul_pow, sq_sqrt (by positivity), mul_pow]
  calc ((S.M * √S.N) ^ i / w)⁻¹ ^ (2 * 𝔰.k) *
        ((2 * S.frameBoxRadius ^ 2) ^ ((i + 1) * i) * (2 ^ (i + 1) * θ ^ (2 * (j - i))) ^ 𝔰.k /
          (w ^ 2 / S.N ^ j.1 * δ) ^ (𝔰.k + i))
    _ = ((2 * S.frameBoxRadius ^ 2) ^ (i + 1) * S.N ^ j.1 / (w ^ 2 * δ)) ^ i *
        (2 ^ (i + 1) * θ ^ (2 * (j - 𝔰.ϱ)) * S.N ^ (j - 𝔰.ϱ) / ((S.M ^ 2) ^ i * δ)) ^ 𝔰.k := by
      rw [h_extra, pow_mul _ 2 𝔰.k, h_jacobian, pow_mul _ (i + 1), pow_add _ 𝔰.k, h_power]
      simp only [div_pow, mul_pow]
      field_simp
    _ ≤ ((2 * S.frameBoxRadius ^ 2) ^ (i + 1) * S.N ^ j.1 / (1 ^ 2 * δ)) ^ i *
        ((S.b ^ 13) ^ i * S.N ^ (j - 𝔰.ϱ) / ((S.M ^ 2) ^ i * δ)) ^ 𝔰.k := by gcongr
    _ = _ := by ring

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
lemma volumeRatioMajorantIntegralBoundAtPlace_nonneg (hb : 0 ≤ S.b) (v : NumberField.InfinitePlace E) :
    0 ≤ S.volumeRatioMajorantIntegralBoundAtPlace j γ v := by
  unfold volumeRatioMajorantIntegralBoundAtPlace
  positivity

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` be a term of cell rank `j ≥ 1` over the block `(c, s, c')` and let `i = min ϱ j`. The
number `volumeRatioMajorantIntegralBoundAtPlace j γ v` bounds the integral of the local majorant
over `X₀ ^ i` at `v`. Its product over the `f` infinite places is at most
`tailScale * (b ^ 13 / M²) ^ (i k f) * normalizedLeadingMinorNorm ^ (-k / 2)`, where `normalizedLeadingMinorNorm` is the absolute norm
of the leading minor of order `j` of `S.frameProducts γ`, divided by `N ^ (2 f)` if `j = ϱ + 1`. -/
lemma prod_volumeRatioMajorantIntegralBoundAtPlace_le (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ)
    (hj : j ≠ 0) :
    ∏ v : NumberField.InfinitePlace E, S.volumeRatioMajorantIntegralBoundAtPlace j γ v ≤
      S.tailScale * (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) *
        (√(S.normalizedLeadingMinorNorm j γ))⁻¹ ^ 𝔰.k := by
  have hb : 2 ≤ S.b := two_le_b
  have hN : 0 < S.N := S.N_prime.pos
  set P : ℝ := ∏ v, ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ with hP
  -- The minor is a nonzero integer of `E`.
  have h_one_le : 1 ≤ P := one_le_prod_norm_Φ (.det fun a b ↦ isIntegral_frameProducts h_over ..)
    h_rank.leadingMinor_ne_zero
  have h_sqrt : √(S.normalizedLeadingMinorNorm j γ) = P / (S.N ^ (j - 𝔰.ϱ)) ^ numInfPlaces E := by
    rw [normalizedLeadingMinorNorm, abs_norm_eq_prod_norm_sq, prod_pow, mul_assoc, pow_mul', ← div_pow,
      sqrt_sq (by positivity), pow_mul]
  have h_small : (((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1) ^ numInfPlaces E / P) ^
      min 𝔰.ϱ j ≤ S.tailScale := by
    have h_exp : (37 * 𝔰.n * 2 + 1) * (min 𝔰.ϱ j + 1) + 60 * 𝔰.n * j ≤ 135 * 𝔰.n ^ 2 := by
      have h_min : min 𝔰.ϱ j + 1 ≤ 𝔰.n := Nat.succ_le_succ (min_le_left 𝔰.ϱ j)
      have h_le : j.1 ≤ 𝔰.n := j.is_le
      have h_sq : 𝔰.n ≤ 𝔰.n ^ 2 := Nat.le_self_pow two_ne_zero 𝔰.n
      calc _ ≤ (37 * 𝔰.n * 2 + 1) * 𝔰.n + 60 * 𝔰.n * 𝔰.n := by gcongr
        _ = 134 * 𝔰.n ^ 2 + 𝔰.n := by ring
        _ ≤ 135 * 𝔰.n ^ 2 := by linarith
    -- Here `frameBoxRadius = b ^ (37 n)`, `2 ≤ b` and `N ≤ b ^ (60 n)`.
    have h_base : (2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1 ≤
        S.b ^ (135 * 𝔰.n ^ 2) := by
      grw [frameBoxRadius, hb, N_le, ← pow_mul, ← pow_succ', ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ S.one_le_b h_exp
    calc _ ≤ ((S.b ^ (135 * 𝔰.n ^ 2)) ^ numInfPlaces E) ^ min 𝔰.ϱ j := by
          grw [← h_one_le, div_one, h_base]
      _ ≤ S.b ^ (135 * 𝔰.n ^ 2 * numInfPlaces E * 𝔰.ϱ) := by
          rw [← pow_mul, ← pow_mul, ← mul_assoc]
          exact pow_le_pow_right₀ S.one_le_b (by grw [min_le_left])
      _ ≤ S.tailScale := pow_le_tailScale (by lia)
  calc ∏ v : InfinitePlace E, S.volumeRatioMajorantIntegralBoundAtPlace j γ v
      ≤ ∏ v : InfinitePlace E, ((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1 /
            ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ min 𝔰.ϱ j *
          ((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ) /
            ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ 𝔰.k :=
        prod_le_prod₀ (fun v _ ↦ volumeRatioMajorantIntegralBoundAtPlace_nonneg b_pos.le v)
          fun v _ ↦ volumeRatioMajorantIntegralBoundAtPlace_le h_rank hj v
    _ = (((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1) ^ numInfPlaces E / P) ^
          min 𝔰.ϱ j * (((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ)) ^
            numInfPlaces E / P) ^ 𝔰.k := by
        rw [prod_mul_distrib, prod_pow, prod_pow, Finset.prod_div_distrib, Finset.prod_div_distrib,
          Finset.prod_const, Finset.prod_const, card_univ]
    _ ≤ S.tailScale * (((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ)) ^
          numInfPlaces E / P) ^ 𝔰.k := by grw [h_small]
    _ = _ := by
        rw [h_sqrt, inv_div]
        ring

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- The sum of the weights `boxCutoffMulInvVolumeRatioPow` over the orbit of `γ` is left invariant
under the subgroup `classUnipotent₀ c`, which permutes the orbit and fixes the frame. -/
lemma tsum_boxCutoffMulInvVolumeRatioPow_ratToInf_mul {i : ℕ} {u : S.G E}
    (hu : u ∈ S.classUnipotent₀ c)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.boxCutoffMulInvVolumeRatioPow c' p i (S.ratToInf u * y) =
      ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.boxCutoffMulInvVolumeRatioPow c' p i y := by
  set orbit : Set (S.G E) := doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c') with h_orbit
  have h_image : (fun p : S.G E ↦ u • p) '' orbit = orbit := by
    rw [Set.image_smul, h_orbit, doubleCoset, ← smul_mul_assoc, ← smul_mul_assoc, smul_coe_set hu]
  conv_lhs => rw [← h_image, tsum_image (S.boxCutoffMulInvVolumeRatioPow c' · _ _) (by simp)]
  simp [boxCutoffMulInvVolumeRatioPow, volumeRatio, negativeProjectionFrameVolume_mul_left,
    ratToInf_mem_besselU0 hu.2]

set_option synthInstance.maxHeartbeats 200000 in
/-- **From the lattice to an integral.** Let `γ` have cell rank `j ≥ 1` (`HasCellRank`) and lie in
`termsOver c s c'`.

One factor `schurIntegral` of Schur's test (the integral of the box cutoff of `c` times the squared
norm of the cut Bessel function times `boxCutoffMulInvVolumeRatioPow`), summed over the orbit of `γ`,
is at most `unipotentCovolume * #BesselCoord` times `tailScale² (b ^ 13 / M²) ^ (i k f)
(leadingIsotropicRowsIndex / √normalizedLeadingMinorNorm) ^ k`. Here `i = min ϱ j`, `k = |κ|` and `f` is the number of
infinite places. Let `Λ` be the lattice of `c` and `A` the span of the isotropic vectors `e_a`. Then
`leadingIsotropicRowsIndex` is the index, in the lattice of the rows of products of `Λ ∩ A` with the frame
of `translateByClassReps c c' γ = h_c⁻¹ γ h_c'`, of the part that comes from the `e_a` with
`a < j`. -/
lemma tsum_schurIntegral_le (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ)
    (hj : j ≠ 0) :
    ∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.schurIntegral c c' δ (min 𝔰.ϱ j) ≤
      .ofReal (S.unipotentCovolume * (card S.BesselCoord * S.tailScale ^ 2 *
        (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) *
        (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) /
          √(S.normalizedLeadingMinorNorm j γ)) ^ 𝔰.k)) := by
  -- Integrate in stages, averaging over the shifts with parameter in a fundamental domain `D` of
  -- the lattice. On each of the `leadingIsotropicRowsIndex ^ k` cosets the mean of the sum of the weights
  -- is at most `tailScale` times the integral of the kernel divided by the volume of `D`, which is
  -- at least `1`.
  have hτ : 2 ≤ S.tailScale := two_le_tailScale
  have hV : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 0 < S.b := b_pos
  let D := S.columnLatticeDomain (Fin (min 𝔰.ϱ j)) c
  obtain ⟨-, hD, hD_vol, hD_finite⟩ :=
    S.columnLatticeDomain_spec (Fin (min 𝔰.ϱ j)) c
  set d : ℕ := min 𝔰.ϱ j * 𝔰.k * numInfPlaces E with hd
  set orbit : Set (S.G E) := doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')
  set index : ℕ := S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)
  -- Instance search finds this only when it is asked directly.
  have : Measure.IsAddHaarMeasure
      (volume : Measure (NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ)) := inferInstance
  let F (y : NumberField.InfinitePlace E → 𝔰.G₁) : ℝ≥0∞ :=
    ∑' p : orbit, S.boxCutoffMulInvVolumeRatioPow c' p (min 𝔰.ϱ j) y
  set C : ℝ≥0∞ :=
    .ofReal (index ^ 𝔰.k) *
      (.ofReal S.tailScale * ∏ v, .ofReal (S.volumeRatioMajorantIntegralBoundAtPlace j γ v)) with hC
  have h_mean (u : NumberField.InfinitePlace E → 𝔰.G₁) (hu : ∀ v, u v ∈ besselU0)
      (y : NumberField.InfinitePlace E → 𝔰.G₁) (hy : y ∈ S.boxedPoints) :
      ∫⁻ x in D, F (u * S.eichlerShift j x * y) ≤ volume D * C := by
    refine le_trans ?_ (le_mul_of_one_le_left' hD_vol)
    rw [hC, lintegral_tsum fun _ ↦ Measurable.aemeasurable (by fun_prop)]
    refine tsum_orbit_le_of_isIntegralTranslateOfFrameModuloIsotropicSpan h_over h_rank
      (fun p ↦ ∫⁻ x in D, S.boxCutoffMulInvVolumeRatioPow c' p _ (u * S.eichlerShift j x * y)) _
      fun B hB p₀ hp₀ l hl ↦ ?_
    let L (v : InfinitePlace E) :=
      triangularFrameChange (min_le_left 𝔰.ϱ j) (y v) (h_rank.det_subframeBlock_ne_zero v)
    have hL (v : InfinitePlace E) :=
      triangularFrameChange_spec (min_le_left 𝔰.ϱ j) (y v) (h_rank.det_subframeBlock_ne_zero v)
    let ω (v : InfinitePlace E) := triangularFrameBasis (min_le_left 𝔰.ϱ j) (y v)
      (realFrameGram (S.ratToInf γ v)) (L v)
    let φ := prodScaledVolumeRatioMajorant j γ p₀ u ω L
    obtain ⟨hφ_meas, hφ_int, hφ_le⟩ :=
      prodScaledVolumeRatioMajorant_spec hB hp₀ hl hu h_over h_rank hy hL
    have h_unfold : ∫⁻ x in D, ∑' w : S.columnLattice (Fin (min 𝔰.ϱ j)) c, φ (w +ᵥ x) =
        ∫⁻ x, φ x := by
      rw [hD.lintegral_eq_tsum'' φ, lintegral_tsum fun _ ↦ Measurable.aemeasurable (by fun_prop)]
    grw [← lintegral_tsum fun _ ↦ Measurable.aemeasurable (by fun_prop), lintegral_mono hφ_le,
      lintegral_const_mul' _ _ ofReal_ne_top, h_unfold, hφ_int]
  have h_inv (u : S.G E) (hu : u ∈ S.classUnipotent₀ c) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      F (S.ratToInf u * y) = F y := tsum_boxCutoffMulInvVolumeRatioPow_ratToInf_mul hu y
  have h_pos : volume D ≠ 0 := (zero_lt_one.trans_le hD_vol).ne'
  calc
    _ = ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
        S.boxCutoff c y * S.besselCutNormSq y * F y := by
      simp (disch := fun_prop) only [schurIntegral, ← lintegral_tsum, ENNReal.tsum_mul_left, F]
    _ ≤ C * (.ofReal S.unipotentCovolume * card S.BesselCoord) :=
      lintegral_boxCutoff_le_of_average c volume measurable_eichlerShift eichlerShift_mem
        (by fun_prop) h_inv D h_pos hD_finite h_mean
    _ ≤ .ofReal (index ^ 𝔰.k * (S.tailScale * (S.tailScale *
          (S.b ^ 13 / S.M ^ 2) ^ d * (√(S.normalizedLeadingMinorNorm j γ))⁻¹ ^ 𝔰.k)) *
          (S.unipotentCovolume * card S.BesselCoord)) := by
      grw [hC, ← ofReal_prod_of_nonneg fun v _ ↦ volumeRatioMajorantIntegralBoundAtPlace_nonneg hb.le v,
        prod_volumeRatioMajorantIntegralBoundAtPlace_le h_over h_rank hj, ← ofReal_natCast]
      simp (disch := positivity) only [← ofReal_mul, ← hd, le_refl]
    _ = _ := by
      simp only [div_pow, inv_pow]
      congr 1
      field_simp

/-- **Schur's test.** Let `S` be admissible data over a CM field `E` with a primitive 5040th root of
unity, with size parameter `b`, `M = p₀ p₁` and `k = dim X₀`. Let `γ` have cell rank `j ≥ 1` and lie
over the block `(c, s, c')`. The square of the sum over its orbit of the absolute amplitudes, taken
with the cut Bessel functions `W♭` (`.cut`), is at most
`(V d τ² (b ^ 13 / M²) ^ (i k f))² (N ^ f / indexNormalizedBorderedMinorNorm) ^ k`.
Here `i = min ϱ j`, `V` is `unipotentCovolume`, the common covolume of the
unipotent groups of the classes, `d` is the number of Bessel coordinates, `τ = tailScale`, `f` is
the number of infinite places, and the gauge `indexNormalizedBorderedMinorNorm` is `N ^ f * normalizedLeadingMinorNorm` divided by the two
indices `leadingIsotropicRowsIndex` of the term. -/
theorem sq_tsum_amplitudeMajorant_doubleCoset_le (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (hj : j ≠ 0) :
    (∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
      S.amplitudeMajorant .cut c c' δ) ^ 2 ≤
      .ofReal ((S.unipotentCovolume * card S.BesselCoord * S.tailScale ^ 2 *
          (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E)) ^ 2 *
        (S.N ^ numInfPlaces E / S.indexNormalizedBorderedMinorNorm j c c' γ) ^ 𝔰.k) := by
  -- By Cauchy–Schwarz the square is at most the product of the sums of the two factors, for `γ`
  -- and for `γ⁻¹`.
  have hN : 0 < S.N := S.N_prime.pos
  have hV : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 0 < S.b := b_pos
  set orbit : Set (S.G E) := doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c') with h_orbit
  have h_schur : (∑' δ : orbit, S.amplitudeMajorant .cut c c' δ) ^ 2 ≤
      (∑' δ : orbit, S.schurIntegral c c' δ (min 𝔰.ϱ j)) *
        ∑' δ : orbit, S.schurIntegral c' c δ.1⁻¹ (min 𝔰.ϱ j) := by
    -- With every set measurable, a sum over the orbit is an integral for the counting measure.
    let : MeasurableSpace (S.G E) := ⊤
    simp only [← lintegral_count]
    exact sq_lintegral_le .of_discrete .of_discrete fun δ ↦ amplitudeMajorant_sq_le _
  -- Inversion maps the orbit of `γ` into that of `γ⁻¹`, which has the same cell rank and minor.
  have h_inverse : ∑' δ : orbit, S.schurIntegral c' c δ.1⁻¹ (min 𝔰.ϱ j) ≤
      ∑' δ : doubleCoset γ⁻¹ (S.classUnipotent₀ c') (S.classUnipotent₀ c),
        S.schurIntegral c' c δ (min 𝔰.ϱ j) := by
    rw [← tsum_image (S.schurIntegral c' c · (min 𝔰.ϱ j)) inv_injective.injOn]
    refine tsum_mono_subtype (S.schurIntegral c' c · (min 𝔰.ϱ j)) ?_
    simp [h_orbit, doubleCoset, mul_assoc, -Set.mul_singleton, -Set.singleton_mul]
  have h_translate_inv : S.translateByClassReps c' c γ⁻¹ = (S.translateByClassReps c c' γ)⁻¹ := by
    simp [translateByClassReps, mul_assoc]
  have h_ratio : S.N ^ numInfPlaces E / S.indexNormalizedBorderedMinorNorm j c c' γ =
      S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) / √(S.normalizedLeadingMinorNorm j γ) *
        (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ /
          √(S.normalizedLeadingMinorNorm j γ)) := by
    rw [h_rank.indexNormalizedBorderedMinorNorm_eq, div_mul_div_comm,
      mul_self_sqrt h_rank.normalizedLeadingMinorNorm_pos.le,
      div_div_eq_mul_div, mul_div_mul_left _ _ (by positivity)]
  grw [h_schur, h_inverse, tsum_schurIntegral_le h_over h_rank hj,
    tsum_schurIntegral_le (termsOver.inv h_over) h_rank.inv hj, normalizedLeadingMinorNorm_inv, h_translate_inv,
    ← ofReal_mul (by positivity), h_ratio, mul_pow _ _ 𝔰.k]
  exact ofReal_le_ofReal (le_of_eq (by ring))

omit [HasPrimitiveRoot5040 E] in
/-- At cell rank `j ≥ 1`, the second moment `cellRankSecondMoment j` is at least `α ^ (8 - 32 i)`
times `identitySecondMoment`. Here `identitySecondMoment` is the order of the reduced image of the
Bessel subgroup `besselS` times the dimension `sourceDim` of the space of source forms, and
`cellRankSecondMoment j` is `mainSecondMoment` for `j = ϱ + 1` and `α ^ (-16)` times
`identitySecondMoment` for `j ≤ ϱ`. -/
lemma div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment (hj : j ≠ 0) :
    S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment ≤
      S.cellRankSecondMoment j := by
  have hτ : 1 ≤ S.tailScale := one_le_two.trans two_le_tailScale
  have h_identityMoment_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  by_cases h_top : 𝔰.ϱ < (j : ℕ)
  · rw [S.cellRankSecondMoment_of_lt h_top]
    calc S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment
        ≤ S.tailScale ^ 8 * S.identitySecondMoment := by
          grw [div_le_self (by positivity) (by bound)]
      _ ≤ S.tailScale ^ 44 * S.identitySecondMoment := by
          gcongr
          lia
      _ ≤ S.mainSecondMoment := tailScale_pow_mul_identitySecondMoment_le
  · have hj_le := le_of_not_gt h_top
    rw [S.cellRankSecondMoment_of_le hj_le]
    have h_min_ne : min 𝔰.ϱ j ≠ 0 := by
      rw [min_eq_right hj_le]
      exact val_ne_zero_iff.2 hj
    calc S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment
        ≤ S.tailScale ^ 8 / S.tailScale ^ 32 * S.identitySecondMoment := by
          grw [← le_self_pow₀ (by bound) h_min_ne]
      _ = S.identitySecondMoment / S.tailScale ^ 24 := by field_simp
      _ ≤ S.identitySecondMoment / S.tailScale ^ 16 := by
          gcongr
          lia

omit [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] in
/-- The field `le_M` of `S` gives `S.b ^ 19 ≤ S.M`, so the factor `S.b ^ 13 / S.M²` is at most
`1 / (S.b ^ 4 S.M)`. -/
lemma b_pow_div_M_sq_le : S.b ^ 13 / (S.M : ℝ) ^ 2 ≤ (S.b ^ 4 * S.M)⁻¹ := by
  have hb_pos : 0 < S.b := b_pos
  have h_pow : S.b ^ 17 ≤ (S.M : ℝ) := (pow_le_pow_right₀ S.one_le_b (by norm_num)).trans S.le_M
  have hM_pos : 0 < (S.M : ℝ) := (pow_pos hb_pos 17).trans_le h_pow
  field_simp
  exact h_pow

/-- Let `γ` lie over the block `(c, s, c')` and have cell rank `j ≥ 1`, and let
`termDiscNorm γ ≤ N ^ f * normalizedLeadingMinorNorm j γ`, so that `maxMinorGaugeAndDiscNorm` equals `indexNormalizedBorderedMinorNorm` at `γ`. Then the
absolute amplitudes of the terms of its orbit, taken with the cut Bessel functions `W♭` (`.cut`),
add up to at most `unipotentCovolume` times `orbitBound`, which is
`α² √(D_j / (n_p (M ^ (2 i f) x) ^ k))` at the gauge `x = maxMinorGaugeAndDiscNorm`. Here `i = min ϱ j`,
`k = dim X₀`, `D_j` is the second moment `cellRankSecondMoment j`, `n_p = normalizedBesselOrderTimesClassCount` and
`α = tailScale`. -/
lemma tsum_amplitudeMajorant_orbit_le (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (hj : j ≠ 0)
    (h_disc_le : S.termDiscNorm γ ≤ S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ) :
    ∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
      S.amplitudeMajorant .cut c c' δ ≤
      .ofReal (S.unipotentCovolume * S.orbitBound j (S.maxMinorGaugeAndDiscNorm j c c' γ)) := by
  classical
  have hτ : 2 ≤ S.tailScale := two_le_tailScale
  have h_identityMoment_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_rankMoment_nonneg : 0 ≤ S.cellRankSecondMoment j := cellRankSecondMoment_nonneg j
  have hV : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb_pos : 0 < S.b := b_pos
  have h_gauge : S.maxMinorGaugeAndDiscNorm j c c' γ = S.indexNormalizedBorderedMinorNorm j c c' γ := by
    rw [h_rank.maxMinorGaugeAndDiscNorm_eq, max_eq_right h_disc_le, h_rank.indexNormalizedBorderedMinorNorm_eq]
  have h_pos : 0 < S.indexNormalizedBorderedMinorNorm j c c' γ :=
    (maxMinorGaugeAndDiscNorm_pos h_over h_rank).trans_eq h_gauge
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, orbitBound, ← ofReal_pow (by positivity)]
  refine (sq_tsum_amplitudeMajorant_doubleCoset_le h_over h_rank hj).trans (ofReal_le_ofReal ?_)
  -- One factor `card S.BesselCoord` is at most `b ^ (2 k f) = tailScale ^ 8`; the other is part
  -- of `identitySecondMoment`.
  have h_dim : (card S.BesselCoord : ℝ) ≤ S.tailScale ^ 8 := by
    grw [HasLevelAndSizeBounds.card_besselCoord_le, pow_mul _ 4 2, tailScale_pow_four]
    exact le_of_eq (by ring)
  have h_gain : (S.tailScale ^ 32) ^ min 𝔰.ϱ j =
      ((S.b ^ 4) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E)) ^ 2 := by
    rw [pow_mul _ 4 8, tailScale_pow_four]
    ring
  rw [h_gauge, mul_pow S.unipotentCovolume, mul_pow (S.tailScale ^ 2), sq_sqrt (by positivity)]
  -- Insert the bounds for `b ^ 13 / M²`, the second moment and the number of coordinates. What is
  -- left is an identity, by the definitions of `identitySecondMoment` and `normalizedBesselOrderTimesClassCount`.
  have h_moment_le : S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment ≤
      S.cellRankSecondMoment j :=
    div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment hj
  have h_ratio_le : S.b ^ 13 / (S.M : ℝ) ^ 2 ≤ (S.b ^ 4 * S.M)⁻¹ := b_pow_div_M_sq_le
  grw [h_ratio_le, ← h_moment_le, ← h_dim, h_gain]
  refine le_of_eq ?_
  simp only [identitySecondMoment, sourceDim, normalizedBesselOrderTimesClassCount, Nat.cast_mul, div_pow, inv_pow,
    mul_inv, mul_pow]
  field_simp
  ring

end PoincareMap.BesselSeriesData
