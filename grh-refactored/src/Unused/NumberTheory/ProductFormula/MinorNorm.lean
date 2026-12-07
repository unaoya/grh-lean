module

public import NumberTheory.ProductFormula.MinorNorm
public import Foundations.LinearAlgebra.General.MatrixMinors.MinorProducts
public import Mathlib.Topology.Algebra.Valued.NormedValued

section MinorNorm

open Analysis MatrixAlgebra

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {F : Type} {K : Type*} [Field F] [NormedField K]
variable {I J J' : Type*} [Fintype I] [DecidableEq I] [Fintype J]

variable [IsUltrametricDist K] in
/-- Multiplication on the right by a matrix with integral entries cannot increase
the maximal minor norm. -/
lemma maximalMinorNorm_mul_right_le (ι : F →+* K) [Fintype J']
    (A : Matrix I J F) {B : Matrix J J' F}
    (hB : ∀ i j, ‖ι (B i j)‖ ≤ 1) :
    maximalMinorNorm ι (A * B) ≤ maximalMinorNorm ι A := by
  refine Finset.sup_le fun e _ ↦ ?_
  rw [submatrix_mul A B id id e Function.bijective_id, submatrix_id_id]
  calc _ ≤ maximalMinorNorm ι A * maximalMinorNorm ι (B.submatrix id e)ᵀ :=
          nnnorm_det_mul_le_maximalMinorNorm ι A (B.submatrix id e)
    _ ≤ maximalMinorNorm ι A * 1 := mul_le_mul_of_nonneg_left
          (maximalMinorNorm_le_one ι fun i j ↦ hB j (e i)) zero_le
    _ = _ := mul_one _

variable [IsUltrametricDist K] in
lemma allMinorNorm_mul_right_le (ι : F →+* K) [Fintype J']
    (A : Matrix I J F) {B : Matrix J J' F} (hB : ∀ i j, ‖ι (B i j)‖ ≤ 1) :
    allMinorNorm ι (A * B) ≤ allMinorNorm ι A := by
  classical
  have h : fromCols (1 : Matrix I I F) (A * B) =
      fromCols (1 : Matrix I I F) A * fromBlocks (1 : Matrix I I F) 0 0 B := by
    simp [fromCols_mul_fromBlocks]
  rw [allMinorNorm, allMinorNorm, h]
  apply maximalMinorNorm_mul_right_le
  rintro (i | i) (j | j)
  · by_cases h : i = j <;> simp [h]
  · simp
  · simp
  · exact hB i j

/-- Scaling columns by factors of norm at least one costs at most the product of their norms.
A nonzero minor uses every selected column only once. -/
lemma maximalMinorNorm_mul_diagonal_le (ι : F →+* K) [DecidableEq J]
    (A : Matrix I J F) {d : J → F} (hd : ∀ j, 1 ≤ ‖ι (d j)‖₊) :
    maximalMinorNorm ι (A * diagonal d) ≤ (∏ j, ‖ι (d j)‖₊) * maximalMinorNorm ι A := by
  classical
  refine Finset.sup_le fun e _ ↦ ?_
  have h_diag : (A * diagonal d).submatrix id e = A.submatrix id e * diagonal (d ∘ e) := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [h_diag, det_mul, det_diagonal, map_mul, nnnorm_mul, map_prod, nnnorm_prod, mul_comm]
  by_cases h_inj : Function.Injective e
  · have h_prod : (∏ i : I, ‖ι (d (e i))‖₊) ≤ ∏ j, ‖ι (d j)‖₊ := by
      let e' : I ↪ J := ⟨e, h_inj⟩
      calc _ = ∏ j ∈ Finset.univ.map e', ‖ι (d j)‖₊ := (prod_map _ _ _).symm
        _ ≤ _ := prod_le_prod_of_subset_of_one_le (subset_univ _) fun j _ _ ↦ hd j
    exact mul_le_mul_of_nonneg h_prod (nnnorm_det_submatrix_le_maximalMinorNorm ι A e) zero_le zero_le
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, e i = e j ∧ i ≠ j := by simpa [Function.Injective] using h_inj
    have h_zero : (A.submatrix id e).det = 0 :=
      det_zero_of_column_eq hne fun k ↦ by simp [hij]
    simp [h_zero]

end Matrix
end

end MinorNorm
