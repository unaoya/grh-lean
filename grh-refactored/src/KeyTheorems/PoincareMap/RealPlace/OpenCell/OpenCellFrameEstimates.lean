module

public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameDiscriminant
public import KeyTheorems.PoincareMap.RealPlace.OpenCell.SobolevBound
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Estimates and changes of frame on the open Gram cell

The entries of a frame Gram matrix and its discriminant control
the operator norms of the matrix and its inverse near the open cell.
The section carries the frame into a pair of frames, and the maps
in the frame fixer relate this pair to the original pair.

## Relation to the literature

Source: undetermined.
-/

/-!
## Sizes at and near a point of Ω

Norms of matrices are `L²` operator norms.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap
namespace RealPlace

open Real Matrix Complex Fintype Metric Norms.L2Operator

/-- A complex matrix of size `l ≤ M` with entries of norm at most `M ^ 2` has operator norm at most
`M ^ 4`. -/
lemma l2_opNorm_le_pow_four {l : ℕ} {M : ℝ} (hl : l ≤ M) {A : Matrix (Fin l) (Fin l) ℂ}
    (hA : ∀ a b : Fin l, ‖A a b‖ ≤ M ^ 2) : ‖A‖ ≤ M ^ 4 := by
  have hM : 0 ≤ M := (Nat.cast_nonneg l).trans hl
  grw [l2_opNorm_le_of_apply hA, card_fin, ← sq, hl, ← pow_add]

lemma oneSubSqNormInvLastDiagonal_le_one {𝔰 : Shape} (Z : 𝔰.FrameMatrix) : oneSubSqNormInvLastDiagonal Z ≤ 1 :=
  sub_le_self 1 (sq_nonneg _)

/-- A lower bound for the discriminant and an upper bound for the entries of
`Z` bound the norms of `Z`, `Z⁻¹` and `ν(Z)⁻¹`. Let `Z` be a complex matrix of size `n = ϱ + 1 ≤ M` with entries of norm
at most `M ^ 2` and with `M⁻¹ ≤ 𝗀(Z)`. Then `Z` lies in Ω, and every `T ≥ M ^ (8 n)` bounds `‖Z⁻¹‖`,
`‖Z‖` and `1 / ν(Z)` (`IsBoundedInCell`). -/
lemma isBoundedInCell_of_inv_le_gramDiscReal {𝔰 : Shape} {M T : ℝ} {Z : 𝔰.FrameMatrix}
    (h_disc : M⁻¹ ≤ gramDiscReal Z) (hM : 𝔰.n ≤ M) (hZ : ∀ a b : Fin (𝔰.ϱ + 1), ‖Z a b‖ ≤ M ^ 2)
    (hT : M ^ (8 * 𝔰.n) ≤ T) : IsBoundedInCell Z T := by
  -- In `M⁻¹ ≤ 𝗀(Z) = |det Z|² ν(Z)²` each factor is bounded above, so each is bounded below.
  have hM_one : 1 ≤ M := (Nat.one_le_cast.2 𝔰.ϱ.succ_pos).trans hM
  have hM_pos : 0 < M := one_pos.trans_le hM_one
  have h_pow (k : ℕ) (hk : k ≤ 8 * 𝔰.n) : M ^ k ≤ T := (pow_le_pow_right₀ hM_one hk).trans hT
  have h_det_le {l : ℕ} (hl : l ≤ 𝔰.n) {A : Matrix (Fin l) (Fin l) ℂ}
      (hA : ∀ a b : Fin l, ‖A a b‖ ≤ M ^ 2) : ‖A.det‖ ≤ (M ^ 4) ^ l := by
    grw [norm_det_le_norm_pow, l2_opNorm_le_pow_four ((Nat.cast_le.2 hl).trans hM) hA, card_fin]
  have h_mem : Z ∈ 𝔰.openCell := mem_openCell_iff.2 (h_disc.trans_lt' (inv_pos.2 hM_pos))
  have h_det_pos : 0 < ‖Z.det‖ := norm_pos_iff.2 h_mem.1
  have h_defect_pos : 0 < oneSubSqNormInvLastDiagonal Z := oneSubSqNormInvLastDiagonal_pos h_mem
  have h_inv : (‖Z.det‖ * √(oneSubSqNormInvLastDiagonal Z))⁻¹ ≤ M := by
    refine inv_le_of_inv_le₀ hM_pos (le_of_sq_le_sq ?_ (by positivity))
    calc M⁻¹ ^ 2 ≤ M⁻¹ := pow_le_of_le_one (by positivity) (by bound) two_ne_zero
      _ ≤ ‖Z.det‖ ^ 2 * oneSubSqNormInvLastDiagonal Z :=
        h_disc.trans_eq (gramDiscReal_eq_norm_det_sq_mul h_mem.1)
      _ = (‖Z.det‖ * √(oneSubSqNormInvLastDiagonal Z)) ^ 2 := by rw [mul_pow, sq_sqrt h_defect_pos.le]
  refine ⟨h_mem, ?_, (l2_opNorm_le_pow_four hM hZ).trans (h_pow 4 (by lia)), ?_⟩
  · -- Cramer's rule: the entries of the adjugate are minors of size `𝔰.ϱ`, up to sign
    have h_det_inv : ‖Z.det‖⁻¹ ≤ M := by grw [← h_inv, oneSubSqNormInvLastDiagonal_le_one, Real.sqrt_one,
      mul_one]
    have h_adj (a b : Fin (𝔰.ϱ + 1)) : ‖Z.adjugate a b‖ ≤ (M ^ 4) ^ 𝔰.ϱ := by
      simpa [adjugate_fin_succ_eq_det_submatrix] using
        h_det_le (A := Z.submatrix b.succAbove a.succAbove) 𝔰.ϱ.le_succ fun i j ↦ hZ _ _
    calc ‖Z⁻¹‖ = ‖Z.det‖⁻¹ * ‖Z.adjugate‖ := by simp [Z.inv_def, norm_smul]
      _ ≤ M * (M ^ 2 * (M ^ 4) ^ 𝔰.ϱ) := by
          grw [h_det_inv, l2_opNorm_le_of_apply h_adj, ← sq, card_fin, hM]
      _ = M ^ (3 + 4 * 𝔰.ϱ) := by ring
      _ ≤ T := h_pow _ (by lia)
  · calc (√(oneSubSqNormInvLastDiagonal Z))⁻¹ ≤ ‖Z.det‖ * M := by
          rwa [mul_inv, inv_mul_le_iff₀ h_det_pos] at h_inv
      _ ≤ M ^ (4 * 𝔰.n + 1) := by grw [h_det_le le_rfl hZ, ← pow_mul, ← pow_succ]
      _ ≤ T := h_pow _ (by lia)

/-- On the ball of radius `P⁻⁶` about `Z`, the discriminant is at least half its value at `Z`
and the matrix, inverse and `ν⁻¹` have norm at most `P`. Let `Z` be a complex matrix of size `n = ϱ + 1` and `M ≥ 8 n`, with
`M⁻¹ ≤ 𝗀(Z)` and entries of `Z` of norm at most `M ^ 2`; let `P ≥ M ^ (9 n)`. Every `Z'` at operator
distance less than `(P ^ 6)⁻¹` from `Z` has `𝗀(Z) / 2 ≤ 𝗀(Z')` and satisfies `IsBoundedInCell Z' P`:
it lies in Ω, and `‖Z'⁻¹‖`, `‖Z'‖`, `1 / ν(Z')` are at most `P`. -/
lemma gramDiscReal_div_two_le_and_isBoundedInCell {𝔰 : Shape} {M P : ℝ} {Z Z' : 𝔰.FrameMatrix}
    (h_disc : M⁻¹ ≤ gramDiscReal Z) (hM : 8 * (𝔰.ϱ + 1) ≤ M)
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), ‖Z a b‖ ≤ M ^ 2) (hP : M ^ (9 * 𝔰.n) ≤ P)
    (hZ' : Z' ∈ ball Z (P ^ 6)⁻¹) :
    gramDiscReal Z / 2 ≤ gramDiscReal Z' ∧ IsBoundedInCell Z' P := by
  -- The number `P / 2` bounds the sizes at `Z`, and `Z'` is a small perturbation of `Z`.
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg 𝔰.ϱ
  have hnM : 𝔰.n ≤ M := (Nat.cast_succ 𝔰.ϱ).trans_le (by linarith)
  have hM_one : 1 ≤ M := by linarith
  have h_pow : M ^ (8 * 𝔰.n) ≤ P / 2 := by
    have h_succ : M ^ (8 * 𝔰.n + 1) ≤ P := (pow_le_pow_right₀ hM_one (by lia)).trans hP
    nlinarith [pow_pos (one_pos.trans_le hM_one) (8 * 𝔰.n), pow_succ M (8 * 𝔰.n)]
  have hM_half : M ≤ P / 2 := (le_self_pow₀ hM_one (by lia)).trans h_pow
  have h_cell : IsBoundedInCell Z (P / 2) :=
    isBoundedInCell_of_inv_le_gramDiscReal h_disc hnM hZ h_pow
  have hP_pos : 0 < P := by linarith
  have h_near : Z' ∈ ball Z ((P / 2) ^ 6)⁻¹ :=
    ball_subset_ball (by grw [half_le_self hP_pos.le]) hZ'
  refine ⟨h_cell.gramDiscReal_div_two_le (by linarith) (hnM.trans hM_half) h_near, ?_⟩
  simpa only [mul_div_cancel₀ P two_ne_zero] using h_cell.of_mem_ball (by linarith) h_near

theorem euclidean_enorm_sq_eq_sum {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I) :
    ‖u‖ₑ ^ 2 = ∑ i : I, ‖u i‖ₑ ^ 2 := by
  simp [enorm, u.nnnorm_eq, ← ENNReal.coe_pow]

end RealPlace
end PoincareMap

section OpenCellBound

open Finset Fintype Subgroup Matrix PoincareMap.RealPlace MeasureTheory Norms.L2Operator ProbabilityTheory
  ENNReal Metric IdemSemiring Measure ComplexConjugate Fin

/-- The pairs `(h, v)` with `h` in the unitary group `U(κ)` of the positive definite middle part and
`v` in the frame-fixing unipotent subgroup `besselU0` of `G₁`. -/
abbrev MatrixAlgebra.Shape.FixerFactors (𝔰 : Shape) : Type :=
  U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0

/-- The matrix `dualFrameCoefficientsInFrame Zᴴ Z` is a coefficient matrix in the formula `gramSectionMatrixOfPair Z Zᴴ` for
the section `γ_Z`. Outside the last row and column its entry at `(i, a)` is
`-(Z⁻¹)_{i,last} (Zᴴ⁻¹)_{last,a} / 2`. -/
lemma PoincareMap.RealPlace.dualFrameCoefficientsInFrame_castSucc_castSucc {𝔰 : Shape} (Z : 𝔰.FrameMatrix) (i a : Fin 𝔰.ϱ) :
    dualFrameCoefficientsInFrame Zᴴ Z i.castSucc a.castSucc =
      -(2⁻¹ * Z⁻¹ i.castSucc (.last 𝔰.ϱ) * Zᴴ⁻¹ (.last 𝔰.ϱ) a.castSucc) := by
  simpa [Fin.castSucc_ne_last, ← conjTranspose_nonsing_inv, mul_assoc] using
    dualFrameCoefficientsInFrame_conjTranspose_castSucc_apply Zᴴ i a.castSucc

/-- The last row of `dualFrameCoefficientsInFrame Zᴴ Z`, a coefficient matrix in the formula `gramSectionMatrixOfPair Z Zᴴ`
for the section `γ_Z`, vanishes outside the last column. -/
lemma PoincareMap.RealPlace.dualFrameCoefficientsInFrame_last_castSucc {𝔰 : Shape} (Z : 𝔰.FrameMatrix) (a : Fin 𝔰.ϱ) :
    dualFrameCoefficientsInFrame Zᴴ Z (.last 𝔰.ϱ) a.castSucc = 0 := by
  simpa [Fin.castSucc_ne_last] using
    dualFrameCoefficientsInFrame_conjTranspose_top_apply Zᴴ a.castSucc

/-- Let `Z` lie in the open cell `𝔰.openCell`: `Z` is invertible and the last diagonal entry of
`Z⁻¹` has absolute value less than 1. Let `γ_Z = gramSection Z`, an element of the unitary group
`G₁` of the hermitian form `h`, whose frame Gram matrix (the matrix of the products
`h(f_j, γ_Z f_l)`) is `Z`. Let `w` be in `besselU`, the group of block upper unitriangular elements
of `G₁`. Let `Z' = realFrameGram (w γ_Z)`, the matrix of the products `h(f_j, w γ_Z f_l)`. For `z`
in `G₁`, the column of `z⁻¹` at the basis vector `e*_a` (dual to `f_a = e_a`) is a combination of
the moved frames at `w γ_Z z` and at `z`, with coefficients built from the entries of `Z'ᴴ⁻¹`, `Z⁻¹`
and `Zᴴ⁻¹`. Here `BesselIndex` indexes the basis `e_a`, `x_j` (`j` in `κ`), `z₀`, `e*_a`, the frame
is `(f_i) = (e₁, …, e_ϱ, z₀)`, and `frameVector y i = y⁻¹ f_i`. -/
lemma PoincareMap.inv_apply_eStar_eq_sum_frameVector {𝔰 : Shape} {Z : 𝔰.FrameMatrix}
    (hZ_mem : Z ∈ 𝔰.openCell) {w : 𝔰.G₁} (hw : w ∈ besselU) (z : 𝔰.G₁) (a : Fin 𝔰.ϱ) :
    (WithLp.toLp 2 fun x : 𝔰.BesselIndex ↦ z⁻¹.val x (eStar a)) =
      ∑ i : Fin (𝔰.ϱ + 1), (realFrameGram (w * gramSection Z))ᴴ⁻¹ i a.castSucc •
          frameVector (w * (gramSection Z * z)) i +
        ∑ i : Fin 𝔰.ϱ, (2⁻¹ * Z⁻¹ i.castSucc (.last 𝔰.ϱ) * Zᴴ⁻¹ (.last 𝔰.ϱ) a.castSucc) •
          frameVector z i.castSucc := by
  -- Read the column off the formula `gramSectionMatrixOfPair` for `γ_Z` (`h_sec`), using that `w` acts on
  -- the frame by `frameMatrix w`, which cancels against the factor of `Z` (`h_frame`).
  set γ : 𝔰.G₁ := gramSection Z
  set Z' : 𝔰.FrameMatrix := realFrameGram (w * γ)
  have hZ : Z = (frameMatrix w)ᴴ * Z' :=
    (realFrameGram_gramSection hZ_mem).symm.trans (realFrameGram_eq_frameMatrix_mul _ hw)
  -- `V`, `N`, `L` are the matrices of `z⁻¹`, `(γ z)⁻¹`, `(w γ z)⁻¹`
  let V : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := z.val.val⁻¹
  let N : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := V * γ.val.val⁻¹
  let L : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := N * w.val.val⁻¹
  have hNγ : N * gramSectionMatrixOfPair Z Zᴴ = V := by simp [N, γ, ← coe_gramSection hZ_mem]
  have hLw : L * w.val.val = N := by simp [L]
  have h_sec : V = N + (V * 𝔰.frameCols - N * 𝔰.frameCols) * 𝔰.frameColsᴴ +
      ((N * 𝔰.frameCols * Zᴴ⁻¹ - V * 𝔰.frameCols * dualFrameCoefficientsInFrame Zᴴ Z) *
          diagLast (𝔰 := 𝔰) (1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry Zᴴ).sqrt⁻¹ - N * 𝔰.dualFrameCols) *
        𝔰.dualFrameColsᴴ := by
    have h_cols : N * gramSectionFrameImage Z Zᴴ = V * 𝔰.frameCols := by
      rw [← gramSectionMatrixOfPair_mul_frameCols, ← Matrix.mul_assoc, hNγ]
    conv_lhs => rw [← hNγ, gramSectionMatrixOfPair]
    simp only [mul_add, mul_one, Matrix.mul_sub, ← Matrix.mul_assoc, h_cols]
  have h_frame : N * 𝔰.frameCols * Zᴴ⁻¹ = L * 𝔰.frameCols * Z'ᴴ⁻¹ := by
    have h_cancel : frameMatrix w * Zᴴ⁻¹ = Z'ᴴ⁻¹ := by
      rw [hZ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_inv_rev]
      simp [det_eq_one_of_unitriangular (frameMatrix_unitriangular hw)]
    rw [← hLw, mul_inclMatrix, submatrix_mul_besselFrame hw, ← h_cancel, mul_inclMatrix,
      Matrix.mul_assoc]
  ext x
  suffices V x (eStar a) = ∑ i, Z'ᴴ⁻¹ i a.castSucc * L x (𝔰.besselFrame i) +
      ∑ i : Fin 𝔰.ϱ, 2⁻¹ * Z⁻¹ i.castSucc (.last 𝔰.ϱ) * Zᴴ⁻¹ (.last 𝔰.ϱ) a.castSucc *
        V x (.inl i) by
    simpa [L, N, V, frameVector, ← Matrix.mul_inv_rev]
  -- the column of `𝔰.dualFrameColsᴴ` at `e*_a` selects the column `a`; that of `𝔰.frameColsᴴ` is 0
  have h_col : V x (eStar a) = (L * 𝔰.frameCols * Z'ᴴ⁻¹) x a.castSucc -
      (V * 𝔰.frameCols * dualFrameCoefficientsInFrame Zᴴ Z) x a.castSucc := by
    conv_lhs => rw [h_sec, h_frame]
    simp [diagLast, eq_comm, mul_apply, diagonal, one_apply, sum_univ_castSucc]
  rw [h_col]
  simp only [mul_inclMatrix, mul_apply, submatrix_apply, id_eq, sum_univ_castSucc,
    besselFrame_castSucc, besselFrame_top, dualFrameCoefficientsInFrame_castSucc_castSucc,
    mul_neg, sum_neg_distrib, dualFrameCoefficientsInFrame_last_castSucc, mul_zero, add_zero,
    sub_neg_eq_add]
  apply congrArg₂ (· + ·)
  · exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)) (mul_comm _ _)
  · exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- A bound for `‖z‖` from the length of `γ_Z z`. Let `n = 𝔰.n = ϱ + 1`, `8 n ≤ M` and
`M ^ (9 n) ≤ R`. Let `M⁻¹ ≤ gramDiscReal Z`, the number |det Z|² − |D_ϱ|² with D_ϱ the leading
principal minor of order ϱ, so that `Z` lies in the open cell, and let `‖Z⁻¹‖ ≤ R`. Suppose that the
vectors `z⁻¹ f_a` of the moved frame have norm at most `M` (`frameBox`), where the frame
`(f_a) = (e₁, …, e_ϱ, z₀)` consists of ϱ + 1 fixed basis vectors of the space on which `G₁` acts,
and that `besselLength (γ_Z z)`, the infimum of `‖s γ_Z z‖ + 1` over `s` in the Bessel subgroup, is
at most `M`. Then the operator norm of `z` is at most `R ^ 5`. -/
lemma PoincareMap.norm_le_of_besselLength_gramSection_mul_le {𝔰 : Shape} {M R : ℝ} {Z : 𝔰.FrameMatrix}
    {z : 𝔰.G₁} (h_size_le : 8 * (𝔰.ϱ + 1) ≤ M) (h_pow_le : M ^ (9 * 𝔰.n) ≤ R)
    (h_disc : M⁻¹ ≤ gramDiscReal Z) (hZ_inv : ‖Z⁻¹‖ ≤ R) (hz : z ∈ frameBox M)
    (h_length : besselLength (gramSection Z * z) ≤ M) :
    ‖(z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R ^ 5 := by
  -- Move `gramSection Z * z` by a unipotent `w` to a point `y` of norm at most `M`. The columns of
  -- `z⁻¹` at the dual vectors are combinations of the frames at `y` and at `z` with bounded
  -- coefficients.
  have hϱ : (0 : ℝ) ≤ 𝔰.ϱ := Nat.cast_nonneg 𝔰.ϱ
  have hM : 1 ≤ M := by linarith
  have hnM : 𝔰.n ≤ M := (Nat.cast_succ 𝔰.ϱ).trans_le (by linarith)
  have hMR : M ≤ R := (le_self_pow₀ hM (by lia)).trans h_pow_le
  have hZ_mem : Z ∈ 𝔰.openCell := mem_openCell_iff.2 (h_disc.trans_lt' (by positivity))
  have hR : 1 ≤ R := hM.trans hMR
  have hϱR : 8 * (𝔰.ϱ + 1) ≤ R := h_size_le.trans hMR
  obtain ⟨w, hw, hw_le⟩ := exists_norm_le_of_besselLength_le h_length
  set y : 𝔰.G₁ := w * (gramSection Z * z) with hy_def
  set Z' : 𝔰.FrameMatrix := realFrameGram (w * gramSection Z) with hZ'_def
  have hy_frame (a : Fin (𝔰.ϱ + 1)) : ‖frameVector y a‖ ≤ M := (norm_frameVector_le a).trans hw_le
  have hz_frame (a : Fin (𝔰.ϱ + 1)) : ‖frameVector z a‖ ≤ M := hz a
  -- `Z'` has entries at most `M ^ 2` and the same `gramDiscReal` as `Z`; this bounds its inverse.
  have hZ'_norm : ‖Z'⁻¹‖ ≤ R := by
    have h_disc_eq : gramDiscReal Z' = gramDiscReal Z := by
      simp [Z', ← BesselSeriesData.frameDisc_frameGram_inv_mul_mul_of_mem_besselU hw (one_mem _),
        realFrameGram_gramSection hZ_mem, gramDiscReal]
    have h_entry (a b : Fin (𝔰.ϱ + 1)) : ‖Z' a b‖ ≤ M ^ 2 := by
      have hz_eq : (w * gramSection Z)⁻¹ * y = z := by simp [y, mul_assoc]
      grw [norm_realFrameGram_le_mul _ y, hz_eq, hy_frame, hz_frame, sq]
    exact (isBoundedInCell_of_inv_le_gramDiscReal (h_disc.trans_eq h_disc_eq.symm) hnM h_entry
      ((pow_le_pow_right₀ hM (by lia)).trans h_pow_le)).norm_inv_le
  -- A column has norm at most `(ϱ + 1) R ^ 2 + ϱ R ^ 3 / 2 ≤ R ^ 4`.
  have h_col (a : Fin 𝔰.ϱ) :
      ‖WithLp.toLp 2 fun x : 𝔰.BesselIndex ↦ z⁻¹.val x (eStar a)‖ ≤ R ^ 4 := by
    have h_count : 𝔰.ϱ + 1 + 𝔰.ϱ * R / 2 ≤ R ^ 2 := by nlinarith only [hϱR, hR]
    grw [inv_apply_eStar_eq_sum_frameVector hZ_mem hw, ← hy_def, ← hZ'_def, norm_add_le,
      norm_sum_le, norm_sum_le]
    simp_rw [norm_smul, ← conjTranspose_nonsing_inv, conjTranspose_apply, norm_mul, norm_star]
    calc _ ≤ ∑ i : Fin (𝔰.ϱ + 1), R * R + ∑ i : Fin 𝔰.ϱ, ‖(2⁻¹ : ℂ)‖ * R * R * R := by
          grw [norm_apply_le_l2_opNorm, norm_apply_le_l2_opNorm, norm_apply_le_l2_opNorm, hZ'_norm,
            hZ_inv, hZ_inv, hy_frame, hz_frame, hMR]
      _ = R ^ 2 * (𝔰.ϱ + 1 + 𝔰.ϱ * R / 2) := by
          simp only [Fin.sum_const, nsmul_eq_mul, norm_inv, Complex.norm_ofNat, Nat.cast_succ]
          ring
      _ ≤ R ^ 4 := by grw [h_count, ← pow_add]
  have hz_box : z ∈ frameBox (R ^ 4) :=
    fun a ↦ (hz a).trans (hMR.trans (le_self_pow₀ hR (by norm_num)))
  calc _ ≤ ‖(z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ + 1 := (lt_add_one _).le
    _ ≤ 8 * (𝔰.ϱ + 1) * R ^ 4 := norm_add_one_le_of_mem_frameBox z hz_box (one_le_pow₀ hR) h_col
    _ ≤ R ^ 5 := by grw [hϱR, ← pow_succ']

/-- Let `8 n ≤ M` and `M ^ (9 n) ≤ R`, where `n = 𝔰.n = ϱ + 1`. Let `M⁻¹ ≤ gramDiscReal Z`, the
number |det Z|² − |D_ϱ|² with D_ϱ the leading principal minor of order ϱ, so that `Z` lies in the
open cell. Let `‖Z⁻¹‖ ≤ R`, and let `γ_Z = gramSection Z`, an element of the unitary group `G₁` with
frame Gram matrix `Z`. Let `s` lie in the Bessel subgroup `besselS`, `v` in the frame-fixing
unipotent group `besselU0` and `h` in `U(κ)`, embedded in `G₁` by `embedH`. Suppose that the moved
frame vectors `z⁻¹ f_a` have norm at most `M` (`frameBox`). If also
`besselLength (s γ_Z (v h)⁻¹ z) ≤ M`, then the operator norm of `v⁻¹ z` is at most `R ^ 5`. -/
lemma PoincareMap.norm_inv_mul_le_of_besselLength_le {𝔰 : Shape} {M R : ℝ} {Z : 𝔰.FrameMatrix}
    {s v z : 𝔰.G₁} {h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)} (h_size_le : 8 * (𝔰.ϱ + 1) ≤ M)
    (h_pow_le : M ^ (9 * 𝔰.n) ≤ R) (h_disc : M⁻¹ ≤ gramDiscReal Z) (hZ_inv : ‖Z⁻¹‖ ≤ R)
    (hs : s ∈ besselS) (hv : v ∈ besselU0) (hz : z ∈ frameBox M)
    (h_length : besselLength (s * (gramSection Z * (v * embedH h)⁻¹) * z) ≤ M) :
    ‖((v⁻¹ * z : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R ^ 5 := by
  -- `(v h)⁻¹ z` has the frame of `z`, and differs from `v⁻¹ z` by the unitary `embedH h`
  have h_box : (v * embedH h)⁻¹ * z ∈ frameBox M := fun a ↦ by
    simpa only [frameVector_mul_of_mem_besselFixer (inv_mem (mul_embedH_mem_besselFixer hv h))]
      using hz a
  rw [mul_assoc, besselLength_besselS_mul hs, mul_assoc] at h_length
  rw [show v⁻¹ * z = embedH h * ((v * embedH h)⁻¹ * z) by simp [mul_assoc], norm_embedH_mul]
  exact norm_le_of_besselLength_gramSection_mul_le h_size_le h_pow_le h_disc hZ_inv h_box h_length

/-- The left frame fixer in the Gram-section factorization. -/
noncomputable def PoincareMap.RealPlace.gramSectionLeftFactor {𝔰 : Shape} {γ : 𝔰.G₁}
    (hγ : realFrameGram γ ∈ 𝔰.openCell) : 𝔰.G₁ :=
  (gramSectionTransport hγ γ rfl)⁻¹

/-- The frame-fixing shift that puts the translated frame pair in Gram-section coordinates. -/
noncomputable def PoincareMap.RealPlace.gramSectionShift {𝔰 : Shape} {γ : 𝔰.G₁}
    (hγ : realFrameGram γ ∈ 𝔰.openCell) (x : 𝔰.FixerFactors) : 𝔰.G₁ :=
  ((gramSection (realFrameGram γ))⁻¹ * gramSectionTransport hγ γ rfl * γ)⁻¹ *
    (x.2 * embedH x.1)⁻¹

/-- Membership in the frame fixer means that left multiplication fixes the
matrix whose columns are the frame. -/
lemma PoincareMap.RealPlace.mem_besselFixer_iff_mul_frameCols {𝔰 : Shape} {u : 𝔰.G₁} :
    u ∈ besselFixer ↔ u.val.val * 𝔰.frameCols = 𝔰.frameCols := by
  rw [mul_inclMatrix]
  constructor
  · intro hu
    ext i a
    exact hu i (𝔰.besselFrame a) ⟨a, rfl⟩
  · rintro hu i j ⟨a, rfl⟩
    exact congrFun (congrFun hu i) a

lemma PoincareMap.RealPlace.gramSectionShift_spec {𝔰 : Shape} {γ : 𝔰.G₁}
    (hγ : realFrameGram γ ∈ 𝔰.openCell) :
    gramSectionLeftFactor hγ ∈ besselS ∧ Measurable (gramSectionShift hγ) ∧
      (∀ x, gramSectionShift hγ x ∈ besselFixer) ∧
      ∀ x : 𝔰.FixerFactors, γ * gramSectionShift hγ x =
        gramSectionLeftFactor hγ * (gramSection (realFrameGram γ) * (x.2 * embedH x.1)⁻¹) := by
  let g := gramSectionTransport hγ γ rfl
  let g' := (gramSection (realFrameGram γ))⁻¹ * g * γ
  obtain ⟨hg, hg_move⟩ := gramSectionTransport_spec hγ γ rfl
  have hg' : g'.val.val * 𝔰.frameCols = 𝔰.frameCols := by
    simp [g', ← show gramSectionTransport hγ γ rfl = g from rfl, hg_move, Matrix.mul_assoc]
  refine ⟨mem_besselS_of_mem_besselFixer (inv_mem (mem_besselFixer_iff_mul_frameCols.2 hg)), ?_, ?_, ?_⟩
  · unfold gramSectionShift
    fun_prop
  · intro x
    exact mul_mem (inv_mem (mem_besselFixer_iff_mul_frameCols.2 hg'))
      (inv_mem (mul_embedH_mem_besselFixer x.2.prop x.1))
  · intro x
    unfold gramSectionShift gramSectionLeftFactor
    group

end OpenCellBound
