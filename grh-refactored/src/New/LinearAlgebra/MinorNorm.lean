module

public import New.ProductFormula.PrimePadicIso

/-! # Norms of matrix minors at a finite place -/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The maximum of the norms of the minors using every row. Repeated columns contribute
zero. The supremum of the empty set is zero. -/
noncomputable def maximalMinorNorm (ι : New.PrimePadicIso) (A : Matrix I J ℂ) : ℝ≥0 :=
  Finset.univ.sup fun e : I → J ↦ ‖ι.iso ((A.submatrix id e).det)‖₊

/-- The maximum of the norms of the minors of all sizes, including the empty minor.
Taking maximal minors after adjoining identity columns includes each complementary minor. -/
noncomputable def allMinorNorm (ι : New.PrimePadicIso) (A : Matrix I J ℂ) : ℝ≥0 :=
  maximalMinorNorm ι (fromCols (1 : Matrix I I ℂ) A)

/-- Any choice of columns gives a norm bounded by the maximal minor norm. -/
lemma nnnorm_det_submatrix_le_maximalMinorNorm (ι : New.PrimePadicIso) (A : Matrix I J ℂ)
    (e : I → J) : ‖ι.iso (A.submatrix id e).det‖₊ ≤ maximalMinorNorm ι A :=
  Finset.le_sup (f := fun e : I → J ↦ ‖ι.iso (A.submatrix id e).det‖₊) (mem_univ e)

lemma one_le_allMinorNorm (ι : New.PrimePadicIso) (A : Matrix I J ℂ) :
    1 ≤ allMinorNorm ι A := by
  have h : (fromCols (1 : Matrix I I ℂ) A).submatrix id Sum.inl = 1 := by ext; rfl
  simpa only [h, det_one, map_one, nnnorm_one, allMinorNorm] using
    nnnorm_det_submatrix_le_maximalMinorNorm ι (fromCols (1 : Matrix I I ℂ) A) Sum.inl

lemma maximalMinorNorm_le_allMinorNorm (ι : New.PrimePadicIso) (A : Matrix I J ℂ) :
    maximalMinorNorm ι A ≤ allMinorNorm ι A := by
  refine Finset.sup_le fun e _ ↦ ?_
  have h : (fromCols (1 : Matrix I I ℂ) A).submatrix id (Sum.inr ∘ e) = A.submatrix id e := by
    ext; rfl
  simpa only [h, allMinorNorm] using
    nnnorm_det_submatrix_le_maximalMinorNorm ι (fromCols (1 : Matrix I I ℂ) A) (Sum.inr ∘ e)

/-- Left multiplication multiplies the maximal minor norm by the norm of the determinant. -/
lemma maximalMinorNorm_mul_left (ι : New.PrimePadicIso) (U : Matrix I I ℂ) (A : Matrix I J ℂ) :
    maximalMinorNorm ι (U * A) = ‖ι.iso U.det‖₊ * maximalMinorNorm ι A := by
  unfold maximalMinorNorm
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  have h : (U * A).submatrix id e = U * A.submatrix id e := by
    ext i j
    simp only [submatrix_apply, id_eq, mul_apply]
  rw [h, det_mul, map_mul, nnnorm_mul]

/-- Scaling a family scales each maximal minor by the scalar to the number of rows. -/
lemma maximalMinorNorm_smul (ι : New.PrimePadicIso) (a : ℂ) (A : Matrix I J ℂ) :
    maximalMinorNorm ι (a • A) = ‖ι.iso a‖₊ ^ Fintype.card I * maximalMinorNorm ι A := by
  have h : a • A = (a • (1 : Matrix I I ℂ)) * A := by simp
  rw [h, maximalMinorNorm_mul_left]
  simp

/-- A minor of a matrix with integral entries has norm at most one. -/
lemma nnnorm_det_le_one (ι : New.PrimePadicIso) {A : Matrix I I ℂ}
    (hA : ∀ i j, ‖ι.iso (A i j)‖ ≤ 1) : ‖ι.iso A.det‖₊ ≤ 1 := by
  let O := (NormedField.valuation (K := PadicAlgCl ι.prime)).integer
  have h_mem (z : PadicAlgCl ι.prime) : z ∈ O ↔ ‖z‖ ≤ 1 := .rfl
  have h_det : ι.iso A.det ∈ O := by
    simp only [det_apply', map_sum, map_mul, map_intCast, map_prod]
    refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun b _ ↦ ?_)
    exact (h_mem _).2 (hA (σ b) b)
  exact (h_mem _).1 h_det

lemma maximalMinorNorm_le_one (ι : New.PrimePadicIso) {A : Matrix I J ℂ}
    (hA : ∀ i j, ‖ι.iso (A i j)‖ ≤ 1) : maximalMinorNorm ι A ≤ 1 :=
  Finset.sup_le fun e _ ↦ nnnorm_det_le_one ι fun i j ↦ hA i (e j)

end Matrix
