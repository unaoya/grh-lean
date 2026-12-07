module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.NearFrameUniqueness
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Coordinates of common vectors of two frames

Uniform independence of a boxed frame bounds its coefficient vectors.
The adjugate of the matrix of frame products supplies coordinates for
vectors in the common part of the frames.

## Relation to the literature

Source: new. Part of the count of near terms of the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

/-!
## Uniform independence of frames at boxed points

At a boxed point `y` the coefficients of a combination of the vectors `y⁻¹ f_l` are bounded by a
power of `b` times its length.
-/

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Finset Norms.L2Operator

/-- If the entries of `A` have norm at most `B`, those of its adjugate have norm at most
`(n ^ 2 * B) ^ n`, as they are minors of order `n` up to sign. -/
lemma norm_adjugate_le {n : ℕ} {B : ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : ∀ i j : Fin (n + 1), ‖A i j‖ ≤ B) (i j : Fin (n + 1)) :
    ‖A.adjugate i j‖ ≤ (n ^ 2 * B) ^ n := by
  have h_minor : ‖A.submatrix j.succAbove i.succAbove‖ ≤ n ^ 2 * B := by
    simpa only [Fintype.card_fin, sq] using
      l2_opNorm_le_of_apply (A := A.submatrix j.succAbove i.succAbove) fun _ _ ↦ hA _ _
  calc ‖A.adjugate i j‖ = ‖(A.submatrix j.succAbove i.succAbove).det‖ := by
        simp [adjugate_fin_succ_eq_det_submatrix]
    _ ≤ ‖A.submatrix j.succAbove i.succAbove‖ ^ n := by
      simpa only [Fintype.card_fin] using
        norm_det_le_norm_pow (x := A.submatrix j.succAbove i.succAbove)
    _ ≤ (n ^ 2 * B) ^ n := by gcongr

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- If the entries of a complex matrix of order `ϱ + 1` have norm at most `b ^ e`, where `b = S.b`
is the size parameter of the data `S`, those of its adjugate have norm at most `b ^ ((2 + e) ϱ)`. -/
lemma norm_adjugate_le_pow {e : ℕ} {A : 𝔰.FrameMatrix}
    (hA : ∀ i j : Fin (𝔰.ϱ + 1), ‖A i j‖ ≤ S.b ^ e) (i j : Fin (𝔰.ϱ + 1)) :
    ‖A.adjugate i j‖ ≤ S.b ^ ((2 + e) * 𝔰.ϱ) := by
  have hb : 0 ≤ S.b := by linarith [S.one_le_b]
  have hϱ : (𝔰.ϱ : ℝ) ≤ S.b := (Nat.cast_le.2 𝔰.ϱ.le_succ).trans S.succ_le_b
  calc ‖A.adjugate i j‖ ≤ (𝔰.ϱ ^ 2 * S.b ^ e) ^ 𝔰.ϱ := norm_adjugate_le hA i j
    _ ≤ (S.b ^ 2 * S.b ^ e) ^ 𝔰.ϱ := by gcongr
    _ = S.b ^ ((2 + e) * 𝔰.ϱ) := by ring

/-- Let `y` be a point of the real unitary group `𝔰.G₁`. Let the vectors `y⁻¹ f_l = frameVector y l`
of the frame `f = (e₁, …, e_ϱ, z)` have length at most `S.frameBoxRadius = b ^ (37 n)`. Let `y` also
have length at most `b ^ (7 n)`. Here `b = S.b`, `ϱ` is the number of hyperbolic planes, and
`n = ϱ + 1`. The length `besselLength y` is the infimum of the operator norm `‖s y‖ + 1` over `s` in
the Bessel subgroup. Then each coefficient `x a` of the combination `∑ x l • frameVector y l` is at
most `b ^ (46 n²)` times the length of the combination. -/
lemma norm_coeff_le_norm_sum_frameVector {y : 𝔰.G₁} (h_box : y ∈ frameBox S.frameBoxRadius)
    (h_size : besselLength y ≤ S.b ^ (7 * 𝔰.n)) (x : Fin (𝔰.ϱ + 1) → ℂ) (a : Fin (𝔰.ϱ + 1)) :
    ‖x a‖ ≤ S.b ^ (46 * 𝔰.n ^ 2) * ‖∑ l : Fin (𝔰.ϱ + 1), x l • frameVector y l‖ := by
  -- Take `u` unipotent with `u y` small, and let `T` be its unitriangular matrix on the frame. As
  -- `u f = (u y) (y⁻¹ f)`, both `T` and `T x` are small, and `x = adj T (T x)`.
  have hb : 0 ≤ S.b := by linarith [S.one_le_b]
  obtain ⟨u, hu, h_small⟩ : ∃ u ∈ besselU, ‖(u * y).val.val‖ ≤ S.b ^ (7 * 𝔰.n) :=
    RealPlace.exists_norm_le_of_besselLength_le h_size
  set T : 𝔰.FrameMatrix := frameMatrix u
  have h_image (x : Fin (𝔰.ϱ + 1) → ℂ) (i : Fin (𝔰.ϱ + 1)) :
      ‖(T *ᵥ x) i‖ ≤ S.b ^ (7 * 𝔰.n) * ‖∑ l, x l • frameVector y l‖ :=
    calc ‖(T *ᵥ x) i‖ = ‖∑ l, x l * u.val (𝔰.besselFrame i) (𝔰.besselFrame l)‖ := by
          rw [mulVec, dotProduct_comm]
          rfl
      _ ≤ ‖(u * y).val.val‖ * ‖∑ l, x l • frameVector y l‖ :=
        norm_sum_le_mul_norm_sum_frameVector id x _
      _ ≤ _ := by gcongr
  have h_entry (i k : Fin (𝔰.ϱ + 1)) : ‖T i k‖ ≤ S.b ^ (7 * 𝔰.n + 37 * 𝔰.n) :=
    calc ‖T i k‖ ≤ S.b ^ (7 * 𝔰.n) * ‖frameVector y k‖ := by
          simpa [Pi.single_apply] using h_image (Pi.single k 1) i
      _ ≤ _ := by
        grw [pow_add, h_box k]
        rfl
  have h_cramer : x a = ∑ i, T.adjugate a i * (T *ᵥ x) i := by
    change x a = (T.adjugate *ᵥ T *ᵥ x) a
    rw [mulVec_mulVec, adjugate_mul, det_eq_one_of_unitriangular (frameMatrix_unitriangular hu),
      one_smul, one_mulVec]
  have h_exponent : 1 + ((2 + (7 * 𝔰.n + 37 * 𝔰.n)) * 𝔰.ϱ + 7 * 𝔰.n) ≤ 46 * 𝔰.n ^ 2 := by
    nlinarith [S.ten_pow_five_le_varrho, (rfl : 𝔰.n = 𝔰.ϱ + 1)]
  calc ‖x a‖ ≤ ∑ i, ‖T.adjugate a i‖ * ‖(T *ᵥ x) i‖ := by
        rw [h_cramer]
        exact norm_sum_le_of_le _ fun i _ ↦ norm_mul_le _ _
    _ ≤ ∑ _ : Fin (𝔰.ϱ + 1), S.b ^ ((2 + (7 * 𝔰.n + 37 * 𝔰.n)) * 𝔰.ϱ) *
          (S.b ^ (7 * 𝔰.n) * ‖∑ l, x l • frameVector y l‖) := by
      gcongr with i
      · exact norm_adjugate_le_pow h_entry a i
      · exact h_image x i
    _ ≤ S.b ^ (1 + ((2 + (7 * 𝔰.n + 37 * 𝔰.n)) * 𝔰.ϱ + 7 * 𝔰.n)) *
          ‖∑ l, x l • frameVector y l‖ := by
      grw [Fin.sum_const, nsmul_eq_mul, S.succ_le_b]
      exact le_of_eq (by ring)
    _ ≤ _ := by grw [pow_le_pow_right₀ S.one_le_b h_exponent]

/-- At the infinite place `v`, for `y` giving a point of `𝔰.G₁` at each infinite place and a column
`x` over `E`: take `frameImage γ *ᵥ x`, embed each coordinate `i` by `Φ v`, divide it by
`S.basisScale v i`, and apply `(y v)⁻¹`. The result is the sum over `k` of
`Φ v (x k) / S.basisScale v (𝔰.besselFrame k)` times `frameVector (((S.ratToInf γ)⁻¹ * y) v) k`. -/
lemma sum_smul_frameVector_eq (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) (v : InfinitePlace E)
    (x : Fin (𝔰.ϱ + 1) → E) :
    ∑ k : Fin (𝔰.ϱ + 1), (Φ v (x k) / S.basisScale v (𝔰.besselFrame k)) •
        frameVector (((S.ratToInf γ)⁻¹ * y) v) k =
      .toLp 2 ((((y v)⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        fun i : 𝔰.BesselIndex ↦ Φ v ((frameImage γ *ᵥ x) i) / S.basisScale v i) := by
  ext i
  calc _ = ∑ k, ∑ m, Φ v (x k) / S.basisScale v (𝔰.besselFrame k) * ((y v)⁻¹.val i m *
          (Φ v (γ.val m (𝔰.besselFrame k)) *
            (S.basisScale v (𝔰.besselFrame k) / S.basisScale v m))) := by
        simp [frameVector, mul_apply, mul_sum, -Fintype.sum_sum_type]
    _ = ∑ m, ∑ k, (y v)⁻¹.val i m *
          (Φ v (γ.val m (𝔰.besselFrame k)) * Φ v (x k) / S.basisScale v m) := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ ↦ sum_congr rfl fun k _ ↦ ?_
      have h_ne : S.basisScale v (𝔰.besselFrame k) ≠ 0 := S.basisScale_ne_zero v _
      field_simp
    _ = _ := by simp [mulVec, dotProduct, mul_sum, Finset.sum_div, -Fintype.sum_sum_type]

/-- Let `S` satisfy the standing hypotheses `S.HasLevelAndSizeBounds`, which give `1 ≤ |κ_v| ≤ b ^ 23` for
`κ_v = S.realM v` and `b = S.b`. At the infinite place `v` of the CM field `E`, the scale factors
`S.basisScale v` of the normalised basis at two vectors of the frame differ in norm by a factor at
most `b ^ (23 ϱ)`. -/
lemma norm_basisScale_besselFrame_le [S.HasLevelAndSizeBounds] (v : InfinitePlace E) (a k : Fin (𝔰.ϱ + 1)) :
    ‖S.basisScale v (𝔰.besselFrame a)‖ ≤
      S.b ^ (23 * 𝔰.ϱ) * ‖S.basisScale v (𝔰.besselFrame k)‖ := by
  have hκ : 1 ≤ |S.realM v| := one_le_abs_realM v
  have h_pow : |S.realM v| ^ (𝔰.ϱ - a) ≤ S.b ^ (23 * 𝔰.ϱ) * |S.realM v| ^ (𝔰.ϱ - k) :=
    calc |S.realM v| ^ (𝔰.ϱ - a) ≤ |S.realM v| ^ 𝔰.ϱ := pow_le_pow_right₀ hκ (𝔰.ϱ.sub_le a)
      _ ≤ S.b ^ (23 * 𝔰.ϱ) := by grw [abs_realM_le, pow_mul]
      _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (by linarith [S.one_le_b]) _) (one_le_pow₀ hκ)
  simp only [basisScale_besselFrame, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← mul_div_assoc]
  gcongr

/-- Let `S` satisfy the standing hypotheses `S.HasLevelAndSizeBounds` on the level and the sizes, and let `v`
be an infinite place of the CM field `E`. Let the frame vectors `z⁻¹ f_k` at `z` have length at most
`S.frameBoxRadius = b ^ (37 n)`. Take their combination whose coefficients are numbers `x k` of norm
at most `B` divided by the scale factors `S.basisScale v` of the normalised basis. Its length is at
most `B b ^ (1 + 23 ϱ + 37 n)` divided by the norm of the scale factor of any frame vector `a`,
where `b = S.b` and `n = ϱ + 1`. -/
lemma norm_sum_div_basisScale_smul_frameVector_le [S.HasLevelAndSizeBounds] {z : 𝔰.G₁}
    (h_box : z ∈ frameBox S.frameBoxRadius) (v : InfinitePlace E) {x : Fin (𝔰.ϱ + 1) → ℂ} {B : ℝ}
    (hx : ∀ k : Fin (𝔰.ϱ + 1), ‖x k‖ ≤ B) (a : Fin (𝔰.ϱ + 1)) :
    ‖∑ k : Fin (𝔰.ϱ + 1), (x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
      B * S.b ^ (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n) / ‖S.basisScale v (𝔰.besselFrame a)‖ := by
  have hb : 0 ≤ S.b := by linarith [S.one_le_b]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hx a)
  have h_term (k : Fin (𝔰.ϱ + 1)) :
      ‖(x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
        B * (S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖) * S.b ^ (37 * 𝔰.n) := by
    have h_scale : ‖S.basisScale v (𝔰.besselFrame k)‖⁻¹ ≤
        S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.2 (S.basisScale_ne_zero v _))
        (norm_pos_iff.2 (S.basisScale_ne_zero v _)), one_mul]
      exact norm_basisScale_besselFrame_le v a k
    have h_frame : ‖frameVector z k‖ ≤ S.b ^ (37 * 𝔰.n) := h_box k
    grw [norm_smul, norm_div, div_eq_mul_inv, hx k, h_scale, h_frame]
  grw [norm_sum_le_of_le _ fun k _ ↦ h_term k, Fin.sum_const, nsmul_eq_mul, S.succ_le_b]
  exact le_of_eq (by ring)

/-- Assume `S.HasLevelAndSizeBounds`, the standing hypotheses on the level and the sizes. Let `γ` be near
(`S.HasBoxOverlap γ`): for some point `y` of `𝔰.G₁` at each infinite place, both `y` and `γ⁻¹ y` lie in
`boxedPoints`. Let `Y` be the first `j` rows of the matrix `S.frameProducts γ` of products
`h(f_i, γ f_l)`, completed by rows of the identity matrix. At every infinite place `v`, with
embedding `Φ v`, the entries of the adjugate of `Y` have norm at most
`S.b ^ ((2 + 134 𝔰.n) 𝔰.ϱ)`. The entries of `Y` are bounded by `S.b ^ (134 𝔰.n)`
using the frame products. In each cofactor of order `ϱ`, the factor `ϱ² ≤ S.b²` accounts
for the additional `2` in the exponent. -/
lemma HasBoxOverlap.norm_adjugate_paddedLeadingRows_le [S.HasLevelAndSizeBounds] {γ : S.G E} (h_near : S.HasBoxOverlap γ)
    (j : Fin (𝔰.ϱ + 2)) (v : InfinitePlace E) (k l : Fin (𝔰.ϱ + 1)) :
    ‖Φ v ((paddedLeadingRows j (S.frameProducts γ)).adjugate k l)‖ ≤
      S.b ^ ((2 + 134 * 𝔰.n) * 𝔰.ϱ) := by
  have h_entry (i m : Fin (𝔰.ϱ + 1)) :
      ‖(Φ v).mapMatrix (paddedLeadingRows j (S.frameProducts γ)) i m‖ ≤ S.b ^ (134 * 𝔰.n) := by
    rw [RingHom.mapMatrix_apply, map_apply, paddedLeadingRows, of_apply]
    split_ifs
    · exact h_near.norm_frameProducts_le v i m
    · simpa using one_le_pow₀ S.one_le_b
    · simpa using pow_nonneg (zero_le_one.trans S.one_le_b) _
  have h_adj := norm_adjugate_le_pow h_entry k l
  rwa [← RingHom.map_adjugate] at h_adj

/-- The coordinates in the isotropic space `A` spanned by `e₁, …, e_ϱ` of the columns `k ≥ j` of
`γ f · adj Y`, where `f` is the frame, `γ f = frameImage γ`, and `Y` consists of the first `j` rows
of the matrix of products completed by rows of `1`; the columns `k < j` are set to `0`. For `γ` of
cell rank `j` these columns lie both in the span of `f` and in the span of `γ f`. There are none
when `j = ϱ + 1`.
The name `sharedVectors` referred to these columns lying in both frame spans at cell rank `j`. -/
noncomputable def sharedIsotropicCoords (S : BesselSeriesData E 𝔰) (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) :
    Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E :=
  of fun (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) ↦
    if j.val ≤ k.val then
      (frameImage γ.val.val * (paddedLeadingRows j (S.frameProducts γ)).adjugate) (.inl a) k
    else 0

/-- The standard-frame coordinates `paddedInverseMovedFrameCoords j γ k` scaled by
`det Y`, where `Y` is the padded matrix of frame products. At cell rank `j` and for `j ≤ k`,
`sharedAdjugateFrameCoords_spec` identifies the resulting vector with column `k` of
`frameImage γ · adj Y`. -/
noncomputable def sharedAdjugateFrameCoords {S : BesselSeriesData E 𝔰} (j : Fin (𝔰.ϱ + 2))
    (γ : S.G E) (k : Fin (𝔰.ϱ + 1)) : Fin (𝔰.ϱ + 1) → E :=
  (paddedLeadingRows j (S.frameProducts γ)).det • paddedInverseMovedFrameCoords j γ k

/-- Let `γ` have cell rank `j` (`S.HasCellRank j γ`). Let `k ≥ j`. Then column `k` of `γ f · adj Y`
lies in the span of the frame `f = frameImage 1`. Here `γ f = frameImage γ`, and `Y` is the first
`j` rows of the matrix of products `S.frameProducts γ`, completed by rows of the identity matrix. -/
lemma HasCellRank.sharedAdjugateFrameCoords_spec {S : BesselSeriesData E 𝔰}
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val) :
    frameImage 1 *ᵥ sharedAdjugateFrameCoords j γ k =
      frameImage γ *ᵥ (paddedLeadingRows j (S.frameProducts γ)).adjugate.col k := by
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j (S.frameProducts γ)
  have hw : frameImage 1 *ᵥ paddedInverseMovedFrameCoords j γ k = frameImage γ *ᵥ Y⁻¹.col k :=
    h.paddedInverseMovedFrameCoords_spec hk
  obtain ⟨-, h_minor, -⟩ := h
  have h_det : Y.det ≠ 0 := by rwa [det_paddedLeadingRows]
  have h_adj : Y.det • Y⁻¹.col k = Y.adjugate.col k := by
    ext i
    simp [Matrix.inv_def, h_det]
  change frameImage 1 *ᵥ (Y.det • paddedInverseMovedFrameCoords j γ k) = frameImage γ *ᵥ Y.adjugate.col k
  rw [← h_adj, mulVec_smul, mulVec_smul, hw]

/-- Left multiplication by an element `u` of `besselU0`, the unipotent elements that fix each vector
of the frame `f`, does not change the matrix of products `h(f_i, γ f_l)`. -/
lemma frameProducts_mul_of_mem_besselU0 {S : BesselSeriesData E 𝔰} {u : S.G E} (hu : u ∈ besselU0)
    (γ : S.G E) : S.frameProducts (u * γ) = S.frameProducts γ := by
  obtain ⟨h_unip, h_fix⟩ : u⁻¹ ∈ besselU ∧ frameMatrix u⁻¹ = 1 := mem_besselU0_iff.1 (inv_mem hu)
  obtain ⟨h_one_unip, h_one⟩ := mem_besselU0_iff.1 (one_mem (besselU0 : Subgroup (S.G E)))
  have h_gram : S.frameProducts (u⁻¹⁻¹ * γ * 1) =
      (frameMatrix u⁻¹)ᴴ * S.frameProducts γ * frameMatrix (1 : S.G E) :=
    frameGram_inv_mul_mul h_unip h_one_unip
  simpa [h_fix, h_one] using h_gram

/-- Let `γ` have cell rank `j` (`S.HasCellRank j γ`) and let `u` be in `besselU0`, the unipotent
elements that fix each vector of the frame `f`. Then `u γ` and `γ` have the same shared vectors (the
first `ϱ` coordinates of the columns `k ≥ j` of `γ f · adj Y`, see `sharedIsotropicCoords`), as these
columns lie in the span of `f`. -/
lemma HasCellRank.sharedIsotropicCoords_mul_of_mem_besselU0 {S : BesselSeriesData E 𝔰}
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) {u : S.G E} (hu : u ∈ besselU0) :
    S.sharedIsotropicCoords j (u * γ) = S.sharedIsotropicCoords j γ := by
  ext a k
  simp only [sharedIsotropicCoords, of_apply, frameProducts_mul_of_mem_besselU0 hu]
  split_ifs with hk
  · set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j (S.frameProducts γ)
    have hw : frameImage 1 *ᵥ sharedAdjugateFrameCoords j γ k = frameImage γ *ᵥ Y.adjugate.col k :=
      h.sharedAdjugateFrameCoords_spec hk
    have h_fix : frameImage (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) = frameImage 1 := by
      simpa using frameImage_mul_of_mem_besselU0 (γ := 1) hu
    have h_col : frameImage (u * γ : S.G E) *ᵥ Y.adjugate.col k =
        frameImage γ *ᵥ Y.adjugate.col k := by
      rw [frameImage_mul, ← mulVec_mulVec, ← hw, ← frameImage_mulVec, h_fix]
    exact congrFun h_col (.inl a)
  · rfl

/-- Let `S` satisfy the standing hypotheses `S.HasLevelAndSizeBounds` on the level and the sizes. Let `γ`
have cell rank `j`. Let `γ` also be near. Let `Y` be the first `j` rows of `S.frameProducts γ`
completed by rows of `1`. If `j ≤ k`, column `k` of `S.sharedIsotropicCoords j γ` consists of the
coordinates along `e₁, …, e_ϱ` of column `k` of `γ f · adj Y`, which lies in the spans of both the
frame `f` and `γ f`. If `k < j`, the column is zero. All these entries have norm at most
`S.b ^ (182 n²)` under the embedding `Φ v` of every infinite place `v`, where `n = ϱ + 1`.
The exponent bounds the sum of the coefficient recovery exponent `46 n²`, the adjugate
exponent `(2 + 134 n) ϱ`, and the frame sum exponent `1 + 23 ϱ + 37 n`. -/
lemma HasCellRank.norm_sharedIsotropicCoords_le [S.HasLevelAndSizeBounds]
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) (h_near : S.HasBoxOverlap γ)
    (v : InfinitePlace E) (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) :
    ‖Φ v (S.sharedIsotropicCoords j γ a k)‖ ≤ S.b ^ (182 * 𝔰.n ^ 2) := by
  -- The vector is `γ f x = f w` with `x` a column of the adjugate of `Y`. At the boxed point
  -- `γ⁻¹ y` its length is bounded because `x` is; at the boxed point `y` this bounds `w`.
  have hb : 1 ≤ S.b := S.one_le_b
  rw [sharedIsotropicCoords, of_apply]
  split_ifs with hk
  swap
  · simpa using pow_nonneg (zero_le_one.trans hb) _
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j (S.frameProducts γ)
  have hY (i : Fin (𝔰.ϱ + 1)) : ‖Φ v (Y.adjugate i k)‖ ≤ S.b ^ ((2 + 134 * 𝔰.n) * 𝔰.ϱ) :=
    h_near.norm_adjugate_paddedLeadingRows_le j v i k
  obtain ⟨y, hy, hγy⟩ := h_near
  have h_box : y v ∈ frameBox S.frameBoxRadius := mem_frameBox_of_mem_boxedPoints hy v
  have h_cut : InCut (y v) S.b := inCut_of_mem_boxedPoints hy v
  set z : 𝔰.G₁ := ((S.ratToInf γ)⁻¹ * y) v
  have hz_box : z ∈ frameBox S.frameBoxRadius := mem_frameBox_of_mem_boxedPoints hγy v
  let w := sharedAdjugateFrameCoords j γ k
  have hw : frameImage 1 *ᵥ w = frameImage γ *ᵥ Y.adjugate.col k :=
    h.sharedAdjugateFrameCoords_spec hk
  have h_entry : (frameImage γ.val.val * Y.adjugate) (.inl a) k = w a.castSucc := by
    change (frameImage γ.val.val *ᵥ Y.adjugate.col k) (.inl a) = _
    rw [← hw, frameImage_one_mulVec, Sum.elim_inl, Fin.init]
  let s (i : Fin (𝔰.ϱ + 1)) : ℂ := S.basisScale v (𝔰.besselFrame i)
  have h_same : ∑ i, (Φ v (w i) / s i) • frameVector (y v) i =
      ∑ i, (Φ v (Y.adjugate i k) / s i) • frameVector z i := by
    calc _ = .toLp 2 ((y v)⁻¹.val.val *ᵥ fun i : 𝔰.BesselIndex ↦
            Φ v ((frameImage 1 *ᵥ w) i) / S.basisScale v i) := by
          simpa only [map_one, inv_one, one_mul, OneMemClass.coe_one, Units.val_one] using
            sum_smul_frameVector_eq (1 : S.G E) y v w
      _ = _ := by
        rw [hw]
        exact (sum_smul_frameVector_eq γ y v (Y.adjugate.col k)).symm
  have h_size : besselLength (y v) ≤ S.b ^ (7 * 𝔰.n) :=
    h_cut.trans (pow_le_pow_right₀ hb (by linarith [S.ten_pow_five_le_varrho]))
  have h_coeff : ‖Φ v (w a.castSucc)‖ / ‖s a.castSucc‖ ≤ S.b ^ (46 * 𝔰.n ^ 2) *
      (S.b ^ ((2 + 134 * 𝔰.n) * 𝔰.ϱ) * S.b ^ (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n)) / ‖s a.castSucc‖ :=
    calc _ ≤ S.b ^ (46 * 𝔰.n ^ 2) * ‖∑ i, (Φ v (w i) / s i) • frameVector (y v) i‖ := by
          rw [← norm_div]
          exact norm_coeff_le_norm_sum_frameVector h_box h_size (fun i ↦ Φ v (w i) / s i) _
      _ ≤ _ := by
        grw [h_same, norm_sum_div_basisScale_smul_frameVector_le hz_box v hY a.castSucc,
          ← mul_div_assoc]
  rw [div_le_div_iff_of_pos_right (norm_pos_iff.2 (S.basisScale_ne_zero v _))] at h_coeff
  have h_exponent : 46 * 𝔰.n ^ 2 + ((2 + 134 * 𝔰.n) * 𝔰.ϱ + (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n)) ≤
      182 * 𝔰.n ^ 2 := by lia
  grw [h_entry, h_coeff, ← pow_add, ← pow_add, pow_le_pow_right₀ hb h_exponent]

end PoincareMap.BesselSeriesData
