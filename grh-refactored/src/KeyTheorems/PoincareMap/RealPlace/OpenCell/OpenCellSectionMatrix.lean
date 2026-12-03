module

public import Foundations.Analysis.General.Analysis.HolomorphicIntegrals
public import KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic

/-!
# The section matrix on the open Gram cell

The open cell consists of invertible frame-product matrices whose
inverse has last diagonal entry of norm below one. The two-variable
section matrix extends the real section and gives local norm and
derivative estimates.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField DiscreteSeries Existence MatrixAlgebra NumberFields UnitaryGroups

namespace MatrixAlgebra.Shape
end MatrixAlgebra.Shape

@[expose] public section

open PoincareMap

noncomputable section

/-!
## The matrix γ_Z on Ω and bounds for it and its derivative

The matrices have a second argument `W`, and `γ_Z` is the value at `W = Zᴴ`. Norms of matrices are
`L²` operator norms.
-/

namespace PoincareMap
namespace RealPlace

open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape

variable {𝔰 : Shape}

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the last diagonal entry ξ(Z) of its inverse.
The name `invCorner` referred to the bottom-right corner of the inverse matrix. -/
def inverseLastDiagonalEntry (Z : 𝔰.FrameMatrix) : ℂ := Z⁻¹ 𝔰.top 𝔰.top

open MatrixAlgebra.Shape in
/-- The set Ω of invertible (ϱ+1)×(ϱ+1) complex matrices whose inverse has last diagonal entry of
absolute value less than 1. -/
def _root_.MatrixAlgebra.Shape.openCell : Set 𝔰.FrameMatrix :=
  {Z : 𝔰.FrameMatrix | det Z ≠ 0 ∧ ‖inverseLastDiagonalEntry Z‖ < 1}

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the real number ν(Z)² = 1 − |ξ|², ξ the last diagonal
entry of Z⁻¹.
The name `oneSubNormSqInvCorner` referred to the squared norm of that corner. -/
def oneSubSqNormInvLastDiagonal (Z : 𝔰.FrameMatrix) : ℝ := 1 - ‖inverseLastDiagonalEntry Z‖ ^ 2

/-- Z lies in Ω (`MatrixAlgebra.Shape.openCell`), and ‖Z⁻¹‖, ‖Z‖ (operator norms) and 1/ν(Z) are at most P,
where ν(Z)² = 1 − |ξ|², ξ the last diagonal entry of Z⁻¹. -/
structure IsBoundedInCell (Z : 𝔰.FrameMatrix) (P : ℝ) : Prop where
  /-- The matrix lies in Ω. -/
  mem_openCell : Z ∈ 𝔰.openCell
  /-- The inverse has operator norm at most P. -/
  norm_inv_le : ‖Z⁻¹‖ ≤ P
  /-- The matrix has operator norm at most P. -/
  norm_le : ‖Z‖ ≤ P
  /-- The number 1/ν(Z) is at most P. -/
  inv_sqrt_oneSubSqNormInvLastDiagonal_le : (√(oneSubSqNormInvLastDiagonal Z))⁻¹ ≤ P

/-- For a complex number x, the (ϱ+1)×(ϱ+1) diagonal matrix diag(1, …, 1, x). -/
def diagLast (x : ℂ) : 𝔰.FrameMatrix := diagonal (snoc 1 x)

/-- For matrices Z and W, the matrix Y(Z, W) with last row (0, …, 0, −1) and other entries
−(W⁻¹)_{a,last}(Z⁻¹)_{last,b}, halved unless b is last. For W = Zᴴ its columns are the coefficients
of the frame F = (e₁, …, e_ϱ, z) in a family F^∨(Z) that is dual to F and has the Gram matrix −ζᴴζ,
with ζ the last row of Z⁻¹.
The name `sectionCoeff` referred to the coefficients used to form the section. -/
def dualFrameCoefficientsInFrame (Z W : 𝔰.FrameMatrix) : 𝔰.FrameMatrix :=
  diagLast (𝔰 := 𝔰) 0 - 1 -
    diagLast (𝔰 := 𝔰) 0 * W⁻¹ * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * Z⁻¹ * diagLast (𝔰 := 𝔰) 2

/-- The matrix (F·Y + F'·diag(1, …, 1, s))·Z, with F the frame, F' = (e*₁, …, e*_ϱ, x_{k₀}),
Y = `PoincareMap.RealPlace.dualFrameCoefficientsInFrame Z W` and s = (1 − ξ(Z) ξ(W))^{1/2}, ξ = `inverseLastDiagonalEntry`.
For Z in Ω and W = Zᴴ the first factor is the family F^∨(Z) dual to F, and the columns of F^∨(Z)·Z are the
images of the frame under γ_Z. The rows are indexed by the basis e_a, x_i (i in κ), z, e*_a
(`BesselIndex`), and k₀ = `𝔰.k₀` is the distinguished index in κ.
The name `sectionFrame` referred to the image of the frame under the section. -/
def gramSectionFrameImage (Z W : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
  (𝔰.frameCols * dualFrameCoefficientsInFrame Z W +
      𝔰.dualFrameCols * diagLast (𝔰 := 𝔰) (1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W).sqrt) * Z

/-- The matrix 1 − FFᴴ − F'F'ᴴ + SFᴴ + (FW⁻¹ − S·Y(W, Z))·diag(1, …, 1, s⁻¹)·F'ᴴ, with F the
frame, F' = (e*₁, …, e*_ϱ, x_{k₀}), S = `PoincareMap.RealPlace.gramSectionFrameImage Z W`,
Y = `PoincareMap.RealPlace.dualFrameCoefficientsInFrame` and s = (1 − ξ(Z) ξ(W))^{1/2}, ξ = `inverseLastDiagonalEntry`.
For Z in Ω and W = Zᴴ it is the matrix of γ_Z, and s = ν(Z). In that case it sends F to F^∨(Z)·Z and F^∨(Zᴴ) to
F·(Zᴴ)⁻¹, and it fixes the x_i with i ≠ k₀; here F^∨(Z) = F·Y(Z, Zᴴ) + F'·diag(1, …, 1, s) is dual
to the frame. Rows and columns are indexed by the basis e_a, x_i (i in κ), z, e*_a (`BesselIndex`),
and k₀ = `𝔰.k₀` is the distinguished index in κ.
The name `sectionMatrix` referred to the matrix obtained from the Gram section. -/
def gramSectionMatrixOfPair (Z W : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + (gramSectionFrameImage Z W - 𝔰.frameCols) * 𝔰.frameColsᴴ +
    ((𝔰.frameCols * W⁻¹ - gramSectionFrameImage Z W * dualFrameCoefficientsInFrame W Z) *
      diagLast (𝔰 := 𝔰) (1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W).sqrt⁻¹ -
      𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ

/-! ### The open set `Ω` -/

lemma mem_openCell {Z : 𝔰.FrameMatrix} : Z ∈ 𝔰.openCell ↔ det Z ≠ 0 ∧ ‖inverseLastDiagonalEntry Z‖ < 1 := Iff.rfl

/-- A matrix in the open cell, the set of invertible `Z` whose inverse has last diagonal entry of
absolute value less than `1`, has nonzero determinant. -/
theorem det_ne_zero_of_mem_openCell {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : Z.det ≠ 0 := hZ.left

lemma inverseLastDiagonalEntry_conjTranspose (Z : 𝔰.FrameMatrix) :
    inverseLastDiagonalEntry Zᴴ = star (inverseLastDiagonalEntry Z) := by
  simp [inverseLastDiagonalEntry, ← conjTranspose_nonsing_inv]

lemma conjTranspose_mem_openCell_iff {Z : 𝔰.FrameMatrix} : Zᴴ ∈ 𝔰.openCell ↔ Z ∈ 𝔰.openCell := by
  simp [mem_openCell, inverseLastDiagonalEntry_conjTranspose]

/-- For invertible `Z`, the number `𝗀(Z) = |det Z|² - |D_ϱ|²` (`gramDiscReal`, with `D_ϱ` the
leading minor of order `ϱ`) equals `|det Z|² ν(Z)²`. -/
lemma gramDiscReal_eq_norm_det_sq_mul {Z : 𝔰.FrameMatrix} (hdet : det Z ≠ 0) :
    gramDiscReal Z = ‖det Z‖ ^ 2 * oneSubSqNormInvLastDiagonal Z := by
  have h_adjugate : Z.adjugate 𝔰.top 𝔰.top = leadingMinor Z 𝔰.top.castSucc :=
    (adjugate_col_last_spec Z).2
  have h_corner : inverseLastDiagonalEntry Z = leadingMinor Z 𝔰.top.castSucc / det Z := by
    simp [inverseLastDiagonalEntry, Z.inv_def, h_adjugate, div_eq_inv_mul]
  simp [gramDiscReal, frameDisc, oneSubSqNormInvLastDiagonal, h_corner, mul_conj', ← ofReal_pow, field]

/-- The set Ω (`openCell`: `Z` invertible and the last diagonal entry of `Z⁻¹` of absolute value
less than `1`) is the set where `𝗀(Z) = |det Z|² - |D_ϱ|²` (`gramDiscReal`) is positive, with `D_ϱ`
the leading minor of order `ϱ`. -/
lemma mem_openCell_iff {Z : 𝔰.FrameMatrix} : Z ∈ 𝔰.openCell ↔ 0 < gramDiscReal Z := by
  by_cases hdet : Z.det = 0
  · simp [mem_openCell, gramDiscReal, frameDisc, hdet, mul_conj', ← ofReal_pow]
  · rw [gramDiscReal_eq_norm_det_sq_mul hdet, mul_pos_iff_of_pos_left (by positivity)]
    simp [mem_openCell, oneSubSqNormInvLastDiagonal, hdet]

/-- The number `𝗀(Z) = |det Z|² - |D_ϱ|²` (`gramDiscReal`, with `D_ϱ` the leading minor of order
`ϱ`) is a continuous function of `Z`. -/
@[fun_prop]
lemma continuous_gramDiscReal : Continuous (gramDiscReal : 𝔰.FrameMatrix → ℝ) := by
  fun_prop [gramDiscReal, frameDisc, leadingMinor]

lemma isOpen_openCell : IsOpen 𝔰.openCell := by
  rw [show 𝔰.openCell = gramDiscReal ⁻¹' Set.Ioi 0 from Set.ext fun _ ↦ mem_openCell_iff]
  exact isOpen_Ioi.preimage continuous_gramDiscReal

lemma oneSubSqNormInvLastDiagonal_pos {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    0 < oneSubSqNormInvLastDiagonal Z := by
  simpa [oneSubSqNormInvLastDiagonal] using (mem_openCell.1 hZ).2

/-- For `Z` in Ω (`openCell`) the complex root `(1 - ξ(Z) ξ(Zᴴ)) ^ (1 / 2)` is the real square root
`ν(Z)` of `1 - |ξ(Z)|²`, where `ξ(Z) = inverseLastDiagonalEntry Z` is the last diagonal entry of `Z⁻¹`. -/
@[simp]
lemma sqrt_eq_sqrt_oneSubSqNormInvLastDiagonal {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry Zᴴ).sqrt = √(oneSubSqNormInvLastDiagonal Z) := by
  have h_eq : 1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry Zᴴ = oneSubSqNormInvLastDiagonal Z := by
    simp [inverseLastDiagonalEntry_conjTranspose, oneSubSqNormInvLastDiagonal, mul_conj']
  simp [h_eq, Complex.sqrt, sqrt_eq_rpow, ofReal_cpow (oneSubSqNormInvLastDiagonal_pos hZ).le]

/-! ### Differentiability -/

/-- For `Z`, `W` in Ω the number `1 - ξ(Z) ξ(W)` lies in the slit plane. Here `ξ` is `inverseLastDiagonalEntry`,
the last diagonal entry of the inverse. -/
lemma one_sub_inverseLastDiagonalEntry_mul_mem_slitPlane {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : 1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W ∈ slitPlane := by
  rw [sub_eq_add_neg]
  refine mem_slitPlane_of_norm_lt_one ?_
  grw [norm_neg, norm_mul, (mem_openCell.1 hW).2.le, mul_one, (mem_openCell.1 hZ).2]

lemma differentiable_diagLast_apply (i j : Fin (𝔰.ϱ + 1)) :
    Differentiable ℂ fun x : ℂ ↦ diagLast (𝔰 := 𝔰) x i j := by
  revert i j
  simp [diagonal, eq_comm, diagLast, forall_fin_succ']

/-- The matrix `gramSectionMatrixOfPair Z W` is holomorphic in `(Z, W)` on `Ω × Ω`, where `Ω` is
`𝔰.openCell`. -/
lemma differentiableAt_gramSectionMatrixOfPair_uncurry {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : DifferentiableAt ℂ (uncurry gramSectionMatrixOfPair) (Z, W) := by
  -- Each entry is a polynomial in the entries of `Z`, `Z⁻¹`, `W⁻¹`, `diagLast s`, `diagLast s⁻¹`,
  -- where `s` is the square root of `1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W`.
  have hZ_unit : IsUnit Z := (isUnit_iff_isUnit_det _).2 (det_ne_zero_of_mem_openCell hZ).isUnit
  have hW_unit : IsUnit W := (isUnit_iff_isUnit_det _).2 (det_ne_zero_of_mem_openCell hW).isUnit
  have h_slit := one_sub_inverseLastDiagonalEntry_mul_mem_slitPlane hZ hW
  have h_arg : DifferentiableAt ℂ
      (fun p : 𝔰.FrameMatrix × 𝔰.FrameMatrix ↦ 1 - inverseLastDiagonalEntry p.1 * inverseLastDiagonalEntry p.2) (Z, W) := by
    simp only [inverseLastDiagonalEntry, nonsing_inv_eq_ringInverse]
    fun_prop (disch := assumption)
  have h_sqrt := (Complex.differentiableAt_sqrt h_slit).comp (Z, W) h_arg
  have hs_ne : (1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W).sqrt ≠ 0 := by
    simp [Complex.sqrt, slitPlane_ne_zero h_slit]
  have h_sqrt_inv := h_sqrt.inv hs_ne
  have h_diag := differentiable_diagLast_apply (𝔰 := 𝔰)
  refine differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 fun j ↦ ?_
  simp only [uncurry_def, gramSectionMatrixOfPair, gramSectionFrameImage, dualFrameCoefficientsInFrame,
    nonsing_inv_eq_ringInverse, mul_apply, Matrix.add_apply, Matrix.sub_apply]
  fun_prop (disch := assumption)

/-- The matrix `gramSectionMatrixOfPair Y Yᴴ` of the section γ_Y (`gramSection`) is a real differentiable
function of `Y` at every point `Z` of Ω (`openCell`). -/
lemma differentiableAt_gramSectionMatrixOfPair {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    DifferentiableAt ℝ (fun Y : 𝔰.FrameMatrix ↦ gramSectionMatrixOfPair Y Yᴴ) Z := by
  -- Restrict the holomorphic map of two variables to the real subspace `W = Zᴴ`.
  exact ((differentiableAt_gramSectionMatrixOfPair_uncurry hZ
    (conjTranspose_mem_openCell_iff.2 hZ)).restrictScalars ℝ).comp Z
    (f := fun Y : 𝔰.FrameMatrix ↦ (Y, star Y)) (by fun_prop)

/-! ### Bounds -/

lemma norm_complex_sqrt_eq_sqrt_norm (z : ℂ) : ‖z.sqrt‖ = √‖z‖ := by
  simp [norm_cpow_of_imp, sqrt_eq_rpow, Complex.sqrt]

lemma norm_diagLast_le (s : ℂ) : ‖diagLast (𝔰 := 𝔰) s‖ ≤ 1 + ‖s‖ := by
  simp [pi_norm_le_iff_of_nonempty, diagLast, forall_fin_succ']

/-- If `‖Z⁻¹‖ ≤ P` and `‖W⁻¹‖ ≤ P` (operator norms), then `‖dualFrameCoefficientsInFrame Z W‖ ≤ 2 + 8 P²`. Here
`dualFrameCoefficientsInFrame Z W` is the matrix with last row `(0, …, 0, -1)` and other entries
`-(W⁻¹)_{a,last} (Z⁻¹)_{last,b}`, halved unless `b` is last. -/
lemma norm_dualFrameCoefficientsInFrame_le {Z W : 𝔰.FrameMatrix} {P : ℝ} (hZ : ‖Z⁻¹‖ ≤ P) (hW : ‖W⁻¹‖ ≤ P) :
    ‖dualFrameCoefficientsInFrame Z W‖ ≤ 2 + 8 * P ^ 2 := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hZ
  have h_head : ‖(diagLast 0 - 1 : 𝔰.FrameMatrix)‖ ≤ 2 := by
    grw [norm_sub_le, norm_diagLast_le]
    norm_num
  have h_half : ‖(1 - diagLast 2⁻¹ : 𝔰.FrameMatrix)‖ ≤ 5 / 2 := by
    grw [norm_sub_le, norm_diagLast_le]
    norm_num
  calc _ ≤ 2 + (1 + ‖(0 : ℂ)‖) * P * (5 / 2) * P * (1 + ‖(2 : ℂ)‖) := by
        grw [dualFrameCoefficientsInFrame, norm_sub_le, h_head, norm_mul₃_le, norm_mul₃_le, hW, h_half, hZ,
          norm_diagLast_le, norm_diagLast_le]
    _ = 2 + 15 / 2 * P ^ 2 := by
        simp only [norm_zero, Complex.norm_ofNat]
        ring
    _ ≤ 2 + 8 * P ^ 2 := by linarith [sq_nonneg P]

/-- For `Z`, `W` in Ω the root `s = (1 - ξ(Z) ξ(W)) ^ (1 / 2)` satisfies `|s| ≤ 2`.
Here `ξ` is `inverseLastDiagonalEntry`, the last diagonal entry of the inverse. -/
lemma norm_sqrt_one_sub_inverseLastDiagonalEntry_mul_le {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : ‖(1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W).sqrt‖ ≤ 2 := by
  rw [norm_complex_sqrt_eq_sqrt_norm, sqrt_le_left zero_le_two]
  grw [norm_sub_le, norm_mul, (mem_openCell.1 hZ).2, (mem_openCell.1 hW).2]
  norm_num

/-- For `Z`, `W` in Ω, the root `s = (1 - ξ(Z) ξ(W)) ^ (1 / 2)` satisfies `|s⁻¹| ≤ 2 / ν(Z)`. -/
lemma norm_inv_sqrt_one_sub_inverseLastDiagonalEntry_mul_le {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) :
    ‖(1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W).sqrt⁻¹‖ ≤ 2 * (√(oneSubSqNormInvLastDiagonal Z))⁻¹ := by
  have h_lower : oneSubSqNormInvLastDiagonal Z / 2 ^ 2 ≤ ‖1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W‖ := by
    grw [← norm_sub_norm_le, norm_mul, (mem_openCell.1 hW).2, norm_one, oneSubSqNormInvLastDiagonal]
    nlinarith [(mem_openCell.1 hZ).2]
  have hν_pos : 0 < oneSubSqNormInvLastDiagonal Z := oneSubSqNormInvLastDiagonal_pos hZ
  grw [norm_inv, norm_complex_sqrt_eq_sqrt_norm, ← h_lower]
  simp [div_eq_mul_inv]

/-- Let `P ≥ 8`. Let Ω = `𝔰.openCell` be the matrices that are invertible and whose inverse has last
diagonal entry of absolute value below 1. Let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at
most `P` (`IsBoundedInCell`). Let `W` lie in Ω with `‖W⁻¹‖ ≤ P`. Then `gramSectionMatrixOfPair Z W` has
operator norm at most `P ^ 12`. -/
lemma norm_gramSectionMatrixOfPair_le_pow {Z W : 𝔰.FrameMatrix} {P : ℝ} (hP : 8 ≤ P)
    (hZ : IsBoundedInCell Z P) (hW : W ∈ 𝔰.openCell) (hW_inv : ‖W⁻¹‖ ≤ P) :
    ‖gramSectionMatrixOfPair Z W‖ ≤ P ^ 12 := by
  have hF : ‖𝔰.frameCols‖ ≤ 1 := norm_inclMatrix_le_one (by simp [Injective, forall_fin_succ'])
  have hF' : ‖𝔰.dualFrameCols‖ ≤ 1 := norm_inclMatrix_le_one (by simp [Injective, forall_fin_succ'])
  set s : ℂ := (1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry W).sqrt
  have hs : ‖s‖ ≤ 2 := norm_sqrt_one_sub_inverseLastDiagonalEntry_mul_le hZ.mem_openCell hW
  have hs_inv : ‖s⁻¹‖ ≤ 2 * P := (norm_inv_sqrt_one_sub_inverseLastDiagonalEntry_mul_le hZ.mem_openCell hW).trans
    (by grw [hZ.inv_sqrt_oneSubSqNormInvLastDiagonal_le])
  have h_frame : ‖gramSectionFrameImage Z W‖ ≤ (5 + 8 * P ^ 2) * P := by
    grw [gramSectionFrameImage, l2_opNorm_mul, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, hF, hF',
      norm_dualFrameCoefficientsInFrame_le hZ.norm_inv_le hW_inv, norm_diagLast_le, hs, hZ.norm_le]
    linarith
  have h_dual : ‖(𝔰.frameCols * W⁻¹ - gramSectionFrameImage Z W * dualFrameCoefficientsInFrame W Z) *
      diagLast (𝔰 := 𝔰) s⁻¹‖ ≤ (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
    grw [l2_opNorm_mul, norm_sub_le, l2_opNorm_mul, l2_opNorm_mul, h_frame, hF,
      norm_dualFrameCoefficientsInFrame_le hW_inv hZ.norm_inv_le, hW_inv, norm_diagLast_le, hs_inv, one_mul]
  calc _ ≤ 3 + (5 + 8 * P ^ 2) * P + (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
        grw [gramSectionMatrixOfPair, norm_add_le, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, norm_sub_le,
          norm_sub_le, h_dual, l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, h_frame, hF, hF,
          hF', hF', norm_one]
        linarith
    _ ≤ P ^ 12 := by
      -- In `t = P - 8 ≥ 0` the difference has nonnegative coefficients.
      obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ 8 + t = P := exists_nonneg_add_of_le hP
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- Let `P ≥ 8` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `P`
(`IsBoundedInCell`). Then the matrix `gramSectionMatrixOfPair Z Zᴴ` of γ_Z has operator norm at most
`P ^ 12`. -/
lemma IsBoundedInCell.norm_gramSectionMatrixOfPair_le_pow {Z : 𝔰.FrameMatrix} {P : ℝ}
    (hZ : IsBoundedInCell Z P) (hP : 8 ≤ P) : ‖gramSectionMatrixOfPair Z Zᴴ‖ ≤ P ^ 12 := by
  refine RealPlace.norm_gramSectionMatrixOfPair_le_pow hP hZ
    (conjTranspose_mem_openCell_iff.2 hZ.mem_openCell) ?_
  simpa [← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose] using hZ.norm_inv_le

/-- Let r > 0 and P ≥ 8, and let every y within r of Z lie in Ω with ‖y⁻¹‖, ‖y‖ and 1/ν(y) at most P
(`IsBoundedInCell`). Then the real derivative at Z of the matrix `gramSectionMatrixOfPair Y Yᴴ` of γ_Y has
norm at most 2P¹²/r. -/
lemma norm_fderiv_gramSectionMatrixOfPair_le {Z : 𝔰.FrameMatrix} {P r : ℝ} (hr : 0 < r) (hP : 8 ≤ P)
    (hball : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
    ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ gramSectionMatrixOfPair Y Yᴴ) Z‖ ≤ 2 * P ^ 12 / r := by
  -- With an independent variable `w` for `xᴴ` the matrix is holomorphic in `(x, w)` and bounded by
  -- `P ^ 12` on the ball about `(Z, Zᴴ)`; the Schwarz lemma then bounds the derivative.
  have h_pair : ∀ p ∈ ball (Z, Zᴴ) r,
      DifferentiableAt ℂ (uncurry gramSectionMatrixOfPair) p ∧ ‖uncurry gramSectionMatrixOfPair p‖ ≤ P ^ 12 := by
    rintro ⟨x, w⟩ hp
    obtain ⟨hx, hw⟩ : x ∈ ball Z r ∧ wᴴ ∈ ball Z r := by
      -- Taking adjoints preserves the distance from `w` to `Zᴴ`.
      simpa [dist_eq_norm, ← l2_opNorm_conjTranspose (w - Zᴴ)] using hp
    have hw_mem : w ∈ 𝔰.openCell := conjTranspose_mem_openCell_iff.1 (hball wᴴ hw).mem_openCell
    have hw_inv : ‖w⁻¹‖ ≤ P := by
      simpa [← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose] using (hball wᴴ hw).norm_inv_le
    exact ⟨differentiableAt_gramSectionMatrixOfPair_uncurry (hball x hx).mem_openCell hw_mem,
      norm_gramSectionMatrixOfPair_le_pow hP (hball x hx) hw_mem hw_inv⟩
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [ball_mem_nhds Z hr] with y hy
  show ‖gramSectionMatrixOfPair y yᴴ - gramSectionMatrixOfPair Z Zᴴ‖ ≤ 2 * P ^ 12 / r * ‖y - Z‖
  have hy_pair : (y, yᴴ) ∈ ball (Z, Zᴴ) r := by
    simpa [← conjTranspose_sub, dist_eq_norm, l2_opNorm_conjTranspose] using hy
  simpa [← conjTranspose_sub, l2_opNorm_conjTranspose] using norm_sub_le_of_holomorphic_bdd
    (fun p hp ↦ (h_pair p hp).1.differentiableWithinAt) (fun p hp ↦ (h_pair p hp).2) hy_pair

/-- Let `r > 0` and `P ≥ 8`. Suppose every `y` in `ball Z r` satisfies `IsBoundedInCell y P`: `y`
lies in Ω, meaning `y` is invertible and the last diagonal entry ξ(y) of y⁻¹ has modulus < 1, and
‖y⁻¹‖, ‖y‖ and 1/ν(y) are at most P. Then `gramSectionMatrixOfPair Z Zᴴ`, the matrix of the section γ_Z ∈ G₁,
has operator norm at most P¹². The real derivative of `Y ↦ gramSectionMatrixOfPair Y Yᴴ` at `Z` has norm at
most 2P¹²/r. -/
lemma norm_gramSectionMatrixOfPair_le_and_norm_fderiv_le {Z : 𝔰.FrameMatrix} {P r : ℝ} (hr : 0 < r)
    (hP : 8 ≤ P) (hball : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
    ‖gramSectionMatrixOfPair Z Zᴴ‖ ≤ P ^ 12 ∧
      ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ gramSectionMatrixOfPair Y Yᴴ) Z‖ ≤ 2 * P ^ 12 / r :=
  ⟨(hball Z (mem_ball_self hr)).norm_gramSectionMatrixOfPair_le_pow hP,
    norm_fderiv_gramSectionMatrixOfPair_le hr hP hball⟩

section Perturbation

/-- Let `T ≥ 4` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T`
(`IsBoundedInCell`). Then a matrix `Y` within `T ^ (-6)` of `Z` is invertible, `‖Y⁻¹‖ ≤ 2 T`, and
`Y⁻¹` is within `2 T ^ (-4)` of `Z⁻¹`. -/
lemma IsBoundedInCell.isUnit_det_and_norm_inv_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    IsUnit Y.det ∧ ‖Y⁻¹‖ ≤ 2 * T ∧ ‖Y⁻¹ - Z⁻¹‖ ≤ 2 * T⁻¹ ^ 4 := by
  -- `Y = Z (1 + Z⁻¹ (Y - Z))` is invertible, and `Y⁻¹ - Z⁻¹ = Y⁻¹ (Z - Y) Z⁻¹` is small.
  rw [mem_ball_iff_norm] at hY
  have hZ_unit : IsUnit Z.det := (RealPlace.mem_openCell.1 hZ.mem_openCell).1.isUnit
  have h_small : T * (T ^ 6)⁻¹ ≤ 2⁻¹ := by
    grw [show T * (T ^ 6)⁻¹ = (T ^ 5)⁻¹ by field, ← hT]
    norm_num
  have hY_unit : IsUnit Y.det := by
    have h_lt : ‖-(Z⁻¹ * (Y - Z))‖ < 1 := by
      grw [norm_neg, norm_mul_le, hZ.norm_inv_le, hY, h_small]
      norm_num
    rw [show Y = Z * (1 - -(Z⁻¹ * (Y - Z))) by
      simp [Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ hZ_unit], det_mul]
    exact hZ_unit.mul ((isUnit_iff_isUnit_det _).1 (Units.oneSub _ h_lt).isUnit)
  have h_diff : ‖Y⁻¹ - Z⁻¹‖ ≤ ‖Y⁻¹‖ * (T * (T ^ 6)⁻¹) := by
    have h_eq : Y⁻¹ - Z⁻¹ = Y⁻¹ * -((Y - Z) * Z⁻¹) := by
      simp [sub_mul, mul_sub, mul_nonsing_inv _ hZ_unit, nonsing_inv_mul_cancel_left _ _ hY_unit]
    grw [h_eq, norm_mul_le, norm_neg, norm_mul_le, hY, hZ.norm_inv_le, mul_comm T]
  have hY_inv : ‖Y⁻¹‖ ≤ 2 * T := by
    grw [h_small] at h_diff
    linarith [norm_le_insert' Y⁻¹ Z⁻¹, hZ.norm_inv_le]
  refine ⟨hY_unit, hY_inv, ?_⟩
  grw [h_diff, hY_inv, show 2 * T * (T * (T ^ 6)⁻¹) = 2 * T⁻¹ ^ 4 by field]

/-- If `T > 0` and `Z` lies in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T` (`IsBoundedInCell`),
then `ν(Z)² = oneSubSqNormInvLastDiagonal Z` is at least `T ^ (-2)`. -/
lemma IsBoundedInCell.inv_sq_le_oneSubSqNormInvLastDiagonal {Z : 𝔰.FrameMatrix} {T : ℝ}
    (hZ : IsBoundedInCell Z T) (hT : 0 < T) : T⁻¹ ^ 2 ≤ oneSubSqNormInvLastDiagonal Z :=
  (le_sqrt' (by positivity)).1
    (inv_le_of_inv_le₀ (sqrt_pos.2 (oneSubSqNormInvLastDiagonal_pos hZ.mem_openCell))
      hZ.inv_sqrt_oneSubSqNormInvLastDiagonal_le)

/-- Write `ν(Z)² = 1 - |ξ(Z)|²` (`oneSubSqNormInvLastDiagonal`), with `ξ(Z)` the last diagonal entry of
`Z⁻¹`. Let `T ≥ 4` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T`
(`IsBoundedInCell`). Then `(1 - 8 / T ^ 2) ν(Z)² ≤ ν(Y)²` for `Y` within `T ^ (-6)` of `Z`. -/
lemma IsBoundedInCell.mul_oneSubSqNormInvLastDiagonal_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    (1 - 8 * T⁻¹ ^ 2) * oneSubSqNormInvLastDiagonal Z ≤ oneSubSqNormInvLastDiagonal Y := by
  -- The corner entry moves by at most `2 / T ^ 4`, while `oneSubSqNormInvLastDiagonal Z ≥ 1 / T ^ 2`.
  obtain ⟨-, -, h_diff⟩ := hZ.isUnit_det_and_norm_inv_le hT hY
  have h_corner : ‖inverseLastDiagonalEntry Y‖ ≤ ‖inverseLastDiagonalEntry Z‖ + 2 * T⁻¹ ^ 4 := by
    grw [norm_le_insert' (inverseLastDiagonalEntry Y) (inverseLastDiagonalEntry Z), ← h_diff]
    exact add_le_add_right (norm_apply_le_l2_opNorm (A := Y⁻¹ - Z⁻¹) 𝔰.top 𝔰.top) _
  have h_sq : ‖inverseLastDiagonalEntry Y‖ ^ 2 ≤ ‖inverseLastDiagonalEntry Z‖ ^ 2 + 8 * T⁻¹ ^ 4 := by
    have h_pow_le : T⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    grw [h_corner]
    nlinarith [(RealPlace.mem_openCell.1 hZ.mem_openCell).2, show 0 ≤ T⁻¹ ^ 4 by positivity]
  have h_lower : T⁻¹ ^ 2 ≤ oneSubSqNormInvLastDiagonal Z :=
    hZ.inv_sq_le_oneSubSqNormInvLastDiagonal (by linarith)
  simp only [oneSubSqNormInvLastDiagonal] at h_lower ⊢
  nlinarith

/-- Let `T ≥ 4` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T`
(`IsBoundedInCell`). Then every `Y` within `T ^ (-6)` of `Z` lies in Ω and satisfies the same bounds
with `2 T` in place of `T`. -/
lemma IsBoundedInCell.of_mem_ball {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    IsBoundedInCell Y (2 * T) := by
  obtain ⟨hY_unit, hY_inv, -⟩ := hZ.isUnit_det_and_norm_inv_le hT hY
  have hνY_lower : ((2 * T)⁻¹) ^ 2 ≤ oneSubSqNormInvLastDiagonal Y := by
    have h_inv : T⁻¹ ^ 2 ≤ 4⁻¹ ^ 2 := by gcongr
    calc ((2 * T)⁻¹) ^ 2 = 4⁻¹ * T⁻¹ ^ 2 := by ring
      _ ≤ (1 - 8 * T⁻¹ ^ 2) * oneSubSqNormInvLastDiagonal Z := by
        nlinarith [hZ.inv_sq_le_oneSubSqNormInvLastDiagonal (by linarith), sq_nonneg T⁻¹]
      _ ≤ oneSubSqNormInvLastDiagonal Y := hZ.mul_oneSubSqNormInvLastDiagonal_le hT hY
  have h_norm : ‖Y‖ ≤ 2 * T := by
    have h_radius : (T ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith [norm_le_insert' Y Z, hZ.norm_le, mem_ball_iff_norm.1 hY]
  have hνY_pos : 0 < oneSubSqNormInvLastDiagonal Y := hνY_lower.trans_lt' (by positivity)
  exact ⟨⟨hY_unit.ne_zero, by simpa [oneSubSqNormInvLastDiagonal] using hνY_pos⟩, hY_inv, h_norm,
    inv_le_of_inv_le₀ (by positivity) ((le_sqrt' (by positivity)).2 hνY_lower)⟩

/-- Let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T` (`IsBoundedInCell`), where
`ν(Z)² = 1 - |ξ(Z)|²` and `ξ(Z)` is the last diagonal entry of `Z⁻¹`. Let `T` be at least `8` and
at least the number `𝔰.n = ϱ + 1` of rows of `Z`. Then `𝗀(Z) / 2 ≤ 𝗀(Y)` for `Y` within `T ^ (-6)`
of `Z`, where `𝗀(Z) = |det Z|² - |D_ϱ|²` (`gramDiscReal`, with `D_ϱ` the leading minor of order `ϱ`)
equals `|det Z|² ν(Z)²` for invertible `Z`. -/
lemma IsBoundedInCell.gramDiscReal_div_two_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 8 ≤ T) (hn : 𝔰.n ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    gramDiscReal Z / 2 ≤ gramDiscReal Y := by
  -- `Z = (1 - (Y - Z) Y⁻¹) Y` compares the determinants; `ν²` shrinks by at most the factor
  -- `1 - 8 / T ^ 2`.
  obtain ⟨hY_unit, hY_inv, -⟩ := hZ.isUnit_det_and_norm_inv_le (by linarith) hY
  let x : ℝ := (T ^ 6)⁻¹ * (2 * T)
  have h_norm : ‖1 - (Y - Z) * Y⁻¹‖ ≤ x + 1 := by
    grw [norm_sub_le, norm_one, norm_mul_le, mem_ball_iff_norm.1 hY, hY_inv, add_comm]
  have h_small : 𝔰.n * x ≤ 1 / 9 := by
    grw [hn, show T * x = 2 / T ^ 4 by simp only [x]; field, ← hT]
    norm_num
  have h_pow : (x + 1) ^ 𝔰.n ≤ 9 / 8 :=
    calc (x + 1) ^ 𝔰.n ≤ Real.exp x ^ 𝔰.n := by grw [Real.add_one_le_exp x]
      _ ≤ Real.exp (1 / 9) := by grw [← Real.exp_nat_mul, h_small]
      _ ≤ 1 / (1 - 1 / 9) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 9 / 8 := by norm_num
  have h_det : ‖Z.det‖ ≤ 9 / 8 * ‖Y.det‖ := by
    have h_factor : Z = (1 - (Y - Z) * Y⁻¹) * Y := by
      simp [Matrix.sub_mul, nonsing_inv_mul_cancel_right _ _ hY_unit]
    conv_lhs => rw [h_factor]
    grw [det_mul, norm_mul, norm_det_le_norm_pow, h_norm, Fintype.card_fin, h_pow]
  have hνZ_pos : 0 < oneSubSqNormInvLastDiagonal Z := oneSubSqNormInvLastDiagonal_pos hZ.mem_openCell
  have hν_ratio : 7 / 8 * oneSubSqNormInvLastDiagonal Z ≤ oneSubSqNormInvLastDiagonal Y := by
    have h_inv : T⁻¹ ^ 2 ≤ 8⁻¹ ^ 2 := by gcongr
    nlinarith [hZ.mul_oneSubSqNormInvLastDiagonal_le (by linarith) hY]
  calc gramDiscReal Z / 2 ≤ (9 / 8 * ‖Y.det‖) ^ 2 * oneSubSqNormInvLastDiagonal Z / 2 := by
        grw [gramDiscReal_eq_norm_det_sq_mul (RealPlace.mem_openCell.1 hZ.mem_openCell).1, h_det]
    _ ≤ ‖Y.det‖ ^ 2 * (7 / 8 * oneSubSqNormInvLastDiagonal Z) := by
        nlinarith [mul_nonneg (sq_nonneg ‖Y.det‖) hνZ_pos.le]
    _ ≤ gramDiscReal Y := by grw [hν_ratio, gramDiscReal_eq_norm_det_sq_mul hY_unit.ne_zero]

end Perturbation

/-- Let `T ≥ 4` and let `𝔰` be a shape (ϱ, κ, k₀). Let `Z` be a complex `(ϱ+1) × (ϱ+1)` matrix in Ω,
with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T` (`IsBoundedInCell`). Then `gramSectionMatrixOfPair Z Zᴴ` has
operator norm at most `T ^ 18`, and its real derivative in `Z` has norm at most `T ^ 25`. -/
theorem IsBoundedInCell.norm_gramSectionMatrixOfPair_le {Z : 𝔰.FrameMatrix} {T : ℝ}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) :
    ‖gramSectionMatrixOfPair Z Zᴴ‖ ≤ T ^ 18 ∧
      ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ gramSectionMatrixOfPair Y Yᴴ) Z‖ ≤ T ^ 25 := by
  obtain ⟨h_value, h_deriv⟩ :=
    RealPlace.norm_gramSectionMatrixOfPair_le_and_norm_fderiv_le (by positivity) (by linarith) fun Y hY ↦
      hZ.of_mem_ball hT hY
  have h_two : (2 * T) ^ 12 ≤ T ^ 18 :=
    calc (2 * T) ^ 12 = 4 ^ 6 * T ^ 12 := by ring
      _ ≤ T ^ 6 * T ^ 12 := by gcongr
      _ = T ^ 18 := by ring
  refine ⟨h_value.trans h_two, h_deriv.trans ?_⟩
  calc 2 * (2 * T) ^ 12 / (T ^ 6)⁻¹ ≤ T * T ^ 18 * T ^ 6 := by
        grw [div_inv_eq_mul, h_two, show 2 ≤ T by linarith]
    _ = T ^ 25 := by ring

end RealPlace
end PoincareMap

end
