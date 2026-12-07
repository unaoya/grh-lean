module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.IntegralFramePartLifts

/-!
# Congruence conditions on the definite parts of frames

The difference of two congruent definite parts gives a compatible
row of coefficients for the isotropic rows of the frame products.
The moduli bound the indices in the successive counts.

## Relation to the literature

Source: new. Congruence conditions on the definite parts of frames, part of the count of the
remaining terms, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E]

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-! ## Congruent parts in `X₀` -/

variable {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ γ' : S.G E}

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` have the same matrix `Z` of products of the standard frame with its image, and
the cell rank `j`. For `γ` this means, with `D_i` the leading minor of order `i` of `Z`: for some
`t` with `t star t = 1` and every index `a ≥ j`, the flags of the frame and of its image share a
vector with leading coefficients `t` and `1` at `a`; `D_j ≠ 0`; and
`S.termDisc γ = |D_{ϱ+1}|² - N² |D_ϱ|²`, with `N = S.N`, is nonzero exactly when `j = ϱ + 1`. Let
`Y` be the first `j` rows of `Z` completed by rows of `1`, and let `v` be the difference of the
coordinates in `X₀` of the two images of the frame. The last column and the columns `k ≥ j` of
`v Y⁻¹` have length below `1` under the complex embedding `Φ w` of every infinite place `w`, as each
is the difference of two vectors of squared length at most `1/5`. -/
lemma HasCellRank.sum_norm_sq_sub_mul_inv_lt_one (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val ∨ k = 𝔰.top) (w : InfinitePlace E) :
    ∑ i : 𝔰.κ, ‖Φ w (((framePartX₀ γ' - framePartX₀ γ) *
      (paddedLeadingRows j (S.frameProducts γ))⁻¹) i k)‖ ^ 2 < 1 := by
  let y (g : S.G E) (i : 𝔰.κ) : E :=
    (frameImage g.val.val *ᵥ (paddedLeadingRows j (S.frameProducts γ))⁻¹.col k) (𝔰.indexX₀ i)
  have hk_top : k.val < j.val → k = 𝔰.top := fun h_lt ↦ hk.resolve_left h_lt.not_ge
  have h_short : 5 * ∑ i : 𝔰.κ, ‖Φ w (y γ i)‖ ^ 2 ≤ 1 :=
    (hγ.mulVec_eStar_eq_zero_and_sum_indexX₀_le k hk_top).right w
  have h_short' : 5 * ∑ i : 𝔰.κ, ‖Φ w (y γ' i)‖ ^ 2 ≤ 1 := by
    simpa only [y, hZ] using (hγ'.mulVec_eStar_eq_zero_and_sum_indexX₀_le k hk_top).right w
  have h_col (i : 𝔰.κ) : ((framePartX₀ γ' - framePartX₀ γ) *
      (paddedLeadingRows j (S.frameProducts γ))⁻¹) i k = y γ' i - y γ i := by
    rw [Matrix.sub_mul]
    rfl
  calc ∑ i : 𝔰.κ, ‖Φ w (((framePartX₀ γ' - framePartX₀ γ) *
          (paddedLeadingRows j (S.frameProducts γ))⁻¹) i k)‖ ^ 2
      = ∑ i : 𝔰.κ, ‖Φ w (y γ' i) - Φ w (y γ i)‖ ^ 2 := by simp only [h_col, map_sub]
    _ ≤ ∑ i : 𝔰.κ, 2 * (‖Φ w (y γ' i)‖ ^ 2 + ‖Φ w (y γ i)‖ ^ 2) := by
      grw [norm_sub_le, add_sq_le]
    _ < 1 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith

/-- The quotient `(M * det Y)⁻¹ • Δ * Y.adjugate`, where `M = S.M`,
`Δ = framePartX₀ γ' - framePartX₀ γ` and `Y` is the matrix of leading rows of
`S.frameProducts γ` padded by rows of the identity. -/
noncomputable def frameDifferenceQuotient (S : BesselSeriesData E 𝔰) (j : Fin (𝔰.ϱ + 2)) (γ γ' : S.G E) :
    Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E :=
  let Y := paddedLeadingRows j (S.frameProducts γ)
  (S.M * Y.det)⁻¹ • (framePartX₀ γ' - framePartX₀ γ) * Y.adjugate

/-- The first `ϱ` columns of `frameDifferenceQuotient`, indexed by `Fin.castSucc`. -/
noncomputable def frameDifferenceColumns (S : BesselSeriesData E 𝔰) (j : Fin (𝔰.ϱ + 2)) (γ γ' : S.G E) :
    Matrix 𝔰.κ (Fin 𝔰.ϱ) E :=
  (S.frameDifferenceQuotient j γ γ').submatrix id Fin.castSucc

omit [HasPrimitiveRoot5040 E] in
/-- For two terms of cell rank `j` with the same integral frame product `Z`, suppose the
columns of the difference `Δ` of their `X₀` frame coordinates lie in `d • S.classLatticeX₀ c`
after embedding in the finite adeles, with `d = M * leadingMinor Z j`. Then the columns of `η = S.frameDifferenceColumns j γ γ'` are
integral in the coordinates `S.classCoordX₀ c`, and `Δ = M • (η * isotropicRows Z)`. -/
lemma HasCellRank.frameDifferenceColumns_spec {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val = ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ d • S.classLatticeX₀ c) :
    let η := S.frameDifferenceColumns j γ γ'
    IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧
      framePartX₀ γ' - framePartX₀ γ = (S.M : E) • (η * isotropicRows (S.frameProducts γ)) := by
  -- Let `v` be the difference and `Y` the first `j` rows of `Z` completed by rows of `1`. Then
  -- `v Y⁻¹ = M η'` with the columns of `η'` in `Λ ∩ X₀`. The last column and the columns `k ≥ j` of
  -- `M η'` are so short that they vanish.
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j (S.frameProducts γ)
  set v : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := framePartX₀ γ' - framePartX₀ γ
  have hM_ne : (S.M : E) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_two.trans_le two_le_M).ne'
  have hδ : Y.det = leadingMinor (S.frameProducts γ) j := det_paddedLeadingRows
  have h_det : Y.det ≠ 0 := hδ.trans_ne hγ.leadingMinor_ne_zero
  rw [← hδ] at hd
  let η' : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (S.M * Y.det)⁻¹ • v * Y.adjugate
  have hη' : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η') := by
    rw [finAdeleMatrix_mul, ← Matrix.mul_assoc]
    exact (isIntMatrix_mul_finAdeleMatrix_inv_smul (mul_ne_zero hM_ne h_det) hd h_congr).mul
      (isIntMatrix_paddedLeadingRows hZ_int).adjugate
  have h_inv : v * Y⁻¹ = (S.M : E) • η' := by
    simp only [η', Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv, mul_inv_cancel_left₀ hM_ne]
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix (v * Y⁻¹)) := by
    simpa [h_inv, finAdeleMatrix_smul] using hη'.smul (natCast_mem (Ô E) S.M)
  have h_zero (i : 𝔰.κ) (k : Fin (𝔰.ϱ + 1)) (hk : j.val ≤ k.val ∨ k = 𝔰.top) : η' i k = 0 := by
    have h_col : (v * Y⁻¹).col k = 0 :=
      col_eq_zero_of_norm_lt_one h_int (hγ.sum_norm_sq_sub_mul_inv_lt_one hγ' hZ hk)
    rw [h_inv] at h_col
    exact (smul_eq_zero_iff_right hM_ne).1 (congrFun h_col i)
  refine ⟨fun r i ↦ hη' r i.castSucc, ?_⟩
  calc v = v * Y⁻¹ * Y := (Y.nonsing_inv_mul_cancel_right v h_det.isUnit).symm
    _ = (S.M : E) • (η'.submatrix id Fin.castSucc * isotropicRows (S.frameProducts γ)) := by
      rw [h_inv, Matrix.smul_mul, mul_paddedLeadingRows_eq_submatrix_mul_isotropicRows h_zero]

/-- Let `γ` and `γ'` have the same matrix `Z = S.frameProducts γ`, with integral entries, of
hermitian products of the standard frame `(e₁, …, e_ϱ, z)` with its image under `γ`, and let `δ` be
the leading minor of `Z` of order `j`. Let both have cell rank `j` (`S.HasCellRank j`): the flags of
the frame and of its image share vectors at all indices from `j` on, up to a number of norm one,
`δ ≠ 0`, and `S.termDisc`, formed from the last two leading minors of `Z`, is nonzero exactly when
`j = ϱ + 1`. Let the idele `d` equal `M δ`. Suppose the coordinates in the definite summand `X₀` of
the images of the frame under `γ'` and `γ` (`framePartX₀`) are congruent modulo `d (Λ ∩ X₀)`. Then
`framePartX₀ (u γ') = framePartX₀ γ` for some `u ∈ S.classUnipotent₀ c`. -/
lemma HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val = ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ d • S.classLatticeX₀ c) :
    ∃ u ∈ S.classUnipotent₀ c, framePartX₀ (u * γ') = framePartX₀ γ := by
  let η := S.frameDifferenceColumns j γ γ'
  obtain ⟨hη, h_diff⟩ :
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧
        framePartX₀ γ' - framePartX₀ γ = (S.M : E) • (η * isotropicRows (S.frameProducts γ)) :=
    hγ.frameDifferenceColumns_spec hγ' hZ hd hZ_int h_congr
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let u := S.eichlerElementOfX₀Columns η hζ.toInteger hζ.toInteger_isPrimitiveRoot
  obtain ⟨hu, h_moved⟩ := eichlerElementOfX₀Columns_spec c hζ.toInteger hζ.toInteger_isPrimitiveRoot hη
  change ∀ γ : S.G E,
    framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ)) at h_moved
  exact ⟨u, hu, by rw [h_moved, hZ, ← h_diff, _root_.sub_sub_cancel]⟩

/-! ## The moduli of the second and the third round -/

variable [S.HasLevelAndSizeBounds]

omit [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] in
/-- An element of `E` whose squared absolute value is at most `b ^ e` at every infinite place has
generalised index at most `b ^ (e f)`, where `b = S.b` and `f` is the number of infinite places. -/
lemma genIndex_algebraMap_le_pow_of_norm_sq_le {x : E} {e : ℕ}
    (h_place : ∀ v : InfinitePlace E, ‖Φ v x‖ ^ 2 ≤ S.b ^ e) :
    genIndex (x : 𝔸f E) ≤ S.b ^ (e * numInfPlaces E) := by
  grw [genIndex_algebraMap, abs_norm_eq_prod_norm_sq, pow_mul, h_place]
  simp

omit [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] in
private lemma mul_level_sq_pow_le_of_le_two {a : ℝ} (ha : 0 ≤ a)
    (h_a : a ≤ S.b ^ (270 * 𝔰.n ^ 2)) {r : ℕ} (hr : r ≤ 2) :
    (S.M : ℝ) ^ 2 * a ^ r ≤ S.b ^ (2 * 𝔰.n ^ 3) := by
  have h_cube : 300 * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := S.mul_sq_le_cube (by norm_num)
  have h_exponent_two : 23 * 2 + 270 * 𝔰.n ^ 2 * 2 ≤ 2 * 𝔰.n ^ 3 := by
    linarith [pow_pos 𝔰.ϱ.succ_pos 2]
  have h_exponent : 23 * 2 + 270 * 𝔰.n ^ 2 * r ≤ 2 * 𝔰.n ^ 3 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _).trans h_exponent_two
  calc (S.M : ℝ) ^ 2 * a ^ r ≤ (S.b ^ 23) ^ 2 * (S.b ^ (270 * 𝔰.n ^ 2)) ^ r := by
        grw [M_le_b_pow, h_a]
      _ ≤ S.b ^ (2 * 𝔰.n ^ 3) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ S.one_le_b h_exponent

omit [HasPrimitiveRoot5040 E] in
/-- Let `S` be admissible, with size parameter `b = S.b` and `M = S.M`, the product of the two level
primes. Let `ϱ = 𝔰.ϱ` and `n = 𝔰.n = ϱ + 1`, and let `f` be the number of infinite places. Let `γ`
be near: for some archimedean point `y`, both `y` and `γ⁻¹ y` lie in `S.boxedPoints`. Let
`δ = leadingMinor (S.frameProducts γ) j` be the leading minor of order `j ≤ ϱ + 1` of the matrix of
products of the standard frame with its image under `γ`. The generalised index of `M δ`, the
absolute value of its norm to `ℚ`, is at most `b ^ (2 n³ f)`. -/
lemma HasBoxOverlap.genIndex_M_mul_leadingMinor_le {γ : S.G E} (j : Fin (𝔰.ϱ + 2)) (h_near : S.HasBoxOverlap γ) :
    genIndex ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by
  refine genIndex_algebraMap_le_pow_of_norm_sq_le fun v ↦ ?_
  calc ‖Φ v (S.M * leadingMinor (S.frameProducts γ) j)‖ ^ 2
      = S.M ^ 2 * ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2 := by simp [mul_pow]
    _ ≤ S.b ^ (2 * 𝔰.n ^ 3) := by
        simpa only [pow_one] using mul_level_sq_pow_le_of_le_two (S := S) (r := 1)
          (sq_nonneg _) (h_near.norm_map_leadingMinor_sq_le j v) (by decide)

omit [S.HasLevelAndSizeBounds] in
omit [HasPrimitiveRoot5040 E] in
/-- If `Z` has integral entries, then the modulus `S.frameModulus j Z = M det (Y Yᴴ)` is integral,
where `M = S.M` and `Y` consists of the first `j` rows of `Z` completed by rows of `1`. -/
lemma frameModulus_mem_integralAdeles_of_isIntegral {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (Z a b)) :
    (S.frameModulus j Z : 𝔸f E) ∈ Ô E := by
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have : IsStarStable O := isStarStable_comap_Ô
  have hY : IsIntMatrix O (paddedLeadingRows j Z) := isIntMatrix_paddedLeadingRows hZ
  exact nsmul_mem (hY.mul hY.conjTranspose).det_mem S.M

omit [HasPrimitiveRoot5040 E] in
/-- Let `S` be admissible, with the size parameter `b = S.b` and the congruence level `M = S.M`, let
`n = ϱ + 1`, and let `f` be the number of infinite places. Let `γ` be near: for some archimedean
point `y`, both `y` and `γ⁻¹ y` lie in `S.boxedPoints`. Let `δ` be the leading minor of any order
`j ≤ ϱ + 1` of the matrix of products of the standard frame with its image under `γ`. The modulus
`S.frameModulus` is `M δ star δ`. Its generalised index, the absolute value of its norm to `ℚ`, is
at most `b ^ (2 n³ f)`. -/
lemma HasBoxOverlap.genIndex_frameModulus_le {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h_near : S.HasBoxOverlap γ) :
    genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by
  refine genIndex_algebraMap_le_pow_of_norm_sq_le fun v ↦ ?_
  calc ‖Φ v (S.frameModulus j (S.frameProducts γ))‖ ^ 2
      = (S.M * ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2) ^ 2 := by
        simp [frameModulus, sq, mul_assoc]
    _ ≤ S.b ^ (2 * 𝔰.n ^ 3) := by
        rw [mul_pow]
        exact mul_level_sq_pow_le_of_le_two (S := S) (sq_nonneg _)
          (h_near.norm_map_leadingMinor_sq_le j v) le_rfl

end PoincareMap.BesselSeriesData
