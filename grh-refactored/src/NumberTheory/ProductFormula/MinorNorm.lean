module

public import Foundations.LinearAlgebra.General.MatrixMinors.MinorProducts
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-! # Norms of matrix minors under a field homomorphism

## Relation to the literature

Source: new. Definitions and estimates set up for this proof.
-/

open Analysis MatrixAlgebra

@[expose] public section


open Finset
open scoped NNReal

namespace Matrix

variable {F : Type} {K : Type*} [Field F] [NormedField K]
variable {I J J' : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The maximum of the norms of the minors using every row. Repeated columns contribute
zero. The supremum of the empty set is zero. -/
noncomputable def maximalMinorNorm (ι : F →+* K) (A : Matrix I J F) : ℝ≥0 :=
  Finset.univ.sup fun e : I → J ↦ ‖ι ((A.submatrix id e).det)‖₊

/-- The maximum of the norms of the minors of all sizes, including the empty minor.
Taking maximal minors after adjoining identity columns includes each complementary minor. -/
noncomputable def allMinorNorm (ι : F →+* K) (A : Matrix I J F) : ℝ≥0 :=
  maximalMinorNorm ι (fromCols (1 : Matrix I I F) A)

/-- Any choice of columns gives a norm bounded by the maximal minor norm. -/
lemma nnnorm_det_submatrix_le_maximalMinorNorm (ι : F →+* K) (A : Matrix I J F)
    (e : I → J) : ‖ι (A.submatrix id e).det‖₊ ≤ maximalMinorNorm ι A :=
  Finset.le_sup (f := fun e : I → J ↦ ‖ι (A.submatrix id e).det‖₊) (mem_univ e)

lemma one_le_allMinorNorm (ι : F →+* K) (A : Matrix I J F) :
    1 ≤ allMinorNorm ι A := by
  have h : (fromCols (1 : Matrix I I F) A).submatrix id Sum.inl = 1 := by ext; rfl
  simpa only [h, det_one, map_one, nnnorm_one, allMinorNorm] using
    nnnorm_det_submatrix_le_maximalMinorNorm ι (fromCols (1 : Matrix I I F) A) Sum.inl

lemma maximalMinorNorm_le_allMinorNorm (ι : F →+* K) (A : Matrix I J F) :
    maximalMinorNorm ι A ≤ allMinorNorm ι A := by
  refine Finset.sup_le fun e _ ↦ ?_
  have h : (fromCols (1 : Matrix I I F) A).submatrix id (Sum.inr ∘ e) = A.submatrix id e := by
    ext; rfl
  simpa only [h, allMinorNorm] using
    nnnorm_det_submatrix_le_maximalMinorNorm ι (fromCols (1 : Matrix I I F) A) (Sum.inr ∘ e)

/-- Left multiplication multiplies the maximal minor norm by the norm of the determinant. -/
lemma maximalMinorNorm_mul_left (ι : F →+* K) (U : Matrix I I F) (A : Matrix I J F) :
    maximalMinorNorm ι (U * A) = ‖ι U.det‖₊ * maximalMinorNorm ι A := by
  unfold maximalMinorNorm
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  have h : (U * A).submatrix id e = U * A.submatrix id e := by
    ext i j
    simp only [submatrix_apply, id_eq, mul_apply]
  rw [h, det_mul, map_mul, nnnorm_mul]

/-- Scaling a family scales each maximal minor by the scalar to the number of rows. -/
lemma maximalMinorNorm_smul (ι : F →+* K) (a : F) (A : Matrix I J F) :
    maximalMinorNorm ι (a • A) = ‖ι a‖₊ ^ Fintype.card I * maximalMinorNorm ι A := by
  have h : a • A = (a • (1 : Matrix I I F)) * A := by simp
  rw [h, maximalMinorNorm_mul_left]
  simp

variable [IsUltrametricDist K] in
/-- A minor of a matrix with integral entries has norm at most one. -/
lemma nnnorm_det_le_one (ι : F →+* K) {A : Matrix I I F}
    (hA : ∀ i j, ‖ι (A i j)‖ ≤ 1) : ‖ι A.det‖₊ ≤ 1 := by
  let O := (NormedField.valuation (K := K)).integer
  have h_mem (z : K) : z ∈ O ↔ ‖z‖ ≤ 1 := .rfl
  have h_det : ι A.det ∈ O := by
    simp only [det_apply', map_sum, map_mul, map_intCast, map_prod]
    refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun b _ ↦ ?_)
    exact (h_mem _).2 (hA (σ b) b)
  exact (h_mem _).1 h_det

variable [IsUltrametricDist K] in
lemma maximalMinorNorm_le_one (ι : F →+* K) {A : Matrix I J F}
    (hA : ∀ i j, ‖ι (A i j)‖ ≤ 1) : maximalMinorNorm ι A ≤ 1 :=
  Finset.sup_le fun e _ ↦ nnnorm_det_le_one ι fun i j ↦ hA i (e j)

/-- The whole-family norm is attained by a minor if it is nonzero. -/
private lemma exists_maximalMinorNorm_eq (ι : F →+* K) {A : Matrix I J F}
    (hA : maximalMinorNorm ι A ≠ 0) :
    ∃ e : I → J, ‖ι (A.submatrix id e).det‖₊ = maximalMinorNorm ι A := by
  have h_nonempty : (univ : Finset (I → J)).Nonempty := by
    by_contra h
    unfold maximalMinorNorm at hA
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty] at hA
    exact hA rfl
  obtain ⟨e, -, h⟩ := Finset.exists_mem_eq_sup _ h_nonempty
    (fun e : I → J ↦ ‖ι (A.submatrix id e).det‖₊)
  exact ⟨e, h.symm⟩

/-- A nonzero maximal minor of largest norm gives a row operation that makes every entry
integral. Cramer's rule expresses each new entry as a quotient with this minor in the denominator. -/
lemma exists_rows_with_det_mul_maximalMinorNorm_eq_one (ι : F →+* K)
    {A : Matrix I J F} (hA : maximalMinorNorm ι A ≠ 0) :
    ∃ U : Matrix I I F, (∀ i j, ‖ι ((U * A) i j)‖ ≤ 1) ∧
      ‖ι U.det‖₊ * maximalMinorNorm ι A = 1 := by
  obtain ⟨e, he⟩ := exists_maximalMinorNorm_eq ι hA
  let B := A.submatrix id e
  have hB : B.det ≠ 0 := fun h ↦ hA (by simpa [B, h] using he.symm)
  refine ⟨B⁻¹, fun i j ↦ ?_, ?_⟩
  · have h_col : B.updateCol i (A.col j) = A.submatrix id (Function.update e i j) := by
      ext a b
      by_cases h : b = i <;> simp [B, h, Function.update]
    have h_entry : (B⁻¹ * A) i j = (B.updateCol i (A.col j)).det / B.det := by
      calc _ = (B⁻¹ *ᵥ A.col j) i := congrFun (Matrix.col_mul_eq_mulVec_col (M := B⁻¹) (N := A) (i := j)) i
        _ = _ := by
          rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
            ← Matrix.cramer_eq_adjugate_mulVec]
          simp [Matrix.cramer_apply, div_eq_mul_inv, mul_comm]
    rw [h_entry, h_col, map_div₀, norm_div]
    have h_le := nnnorm_det_submatrix_le_maximalMinorNorm ι A (Function.update e i j)
    rw [← he] at h_le
    exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero ι).2 hB))).2 h_le
  · rw [← he, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, nnnorm_inv]
    exact inv_mul_cancel₀ (by simp [B, hB])

variable [IsUltrametricDist K] in
/-- Adjoining identity columns lets the determinant estimate also control the row matrix itself. -/
lemma nnnorm_det_mul_allMinorNorm_le_one (ι : F →+* K) {A : Matrix I J F}
    {U : Matrix I I F} (hU : ∀ i j, ‖ι (U i j)‖ ≤ 1)
    (hUA : ∀ i j, ‖ι ((U * A) i j)‖ ≤ 1) :
    ‖ι U.det‖₊ * allMinorNorm ι A ≤ 1 := by
  rw [allMinorNorm, ← maximalMinorNorm_mul_left, mul_fromCols, Matrix.mul_one]
  exact maximalMinorNorm_le_one ι fun i j ↦ Sum.recOn j (hU i) (hUA i)

/-- An integral row operation makes the entries of the matrix integral, with the inverse norm
of its determinant exactly the largest norm of a minor. -/
lemma exists_integral_rows_with_det_mul_allMinorNorm_eq_one (ι : F →+* K)
    (A : Matrix I J F) :
    ∃ U : Matrix I I F, (∀ i j, ‖ι (U i j)‖ ≤ 1) ∧
      (∀ i j, ‖ι ((U * A) i j)‖ ≤ 1) ∧
      ‖ι U.det‖₊ * allMinorNorm ι A = 1 := by
  have h_ne : allMinorNorm ι A ≠ 0 := (zero_lt_one.trans_le (one_le_allMinorNorm ι A)).ne'
  obtain ⟨U, hU, h_det⟩ := exists_rows_with_det_mul_maximalMinorNorm_eq_one ι h_ne
  rw [mul_fromCols, Matrix.mul_one] at hU
  exact ⟨U, fun i j ↦ hU i (.inl j), fun i j ↦ hU i (.inr j), h_det⟩

/-- Reindexing all rows preserves the norm. -/
lemma maximalMinorNorm_submatrix_equiv (ι : F →+* K)
    {I' : Type*} [Fintype I'] [DecidableEq I'] (A : Matrix I J F) (e : I' ≃ I) :
    maximalMinorNorm ι (A.submatrix e id) = maximalMinorNorm ι A := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ ↦ ?_
    have h : (A.submatrix e id).submatrix id c = (A.submatrix id (c ∘ e.symm)).submatrix e e := by
      ext i j
      simp
    rw [h, det_submatrix_equiv_self]
    exact nnnorm_det_submatrix_le_maximalMinorNorm ι A (c ∘ e.symm)
  · refine Finset.sup_le fun c _ ↦ ?_
    have h : (A.submatrix e id).submatrix id (c ∘ e) = (A.submatrix id c).submatrix e e := rfl
    simpa only [h, det_submatrix_equiv_self] using
      nnnorm_det_submatrix_le_maximalMinorNorm ι (A.submatrix e id) (c ∘ e)

variable [IsUltrametricDist K] in
/-- Cauchy–Binet and the ultrametric inequality bound the determinant of a product
by the maximal column and row minors of its factors. -/
lemma nnnorm_det_mul_le_maximalMinorNorm (ι : F →+* K)
    (A : Matrix I J F) (B : Matrix J I F) :
    ‖ι (A * B).det‖₊ ≤ maximalMinorNorm ι A * maximalMinorNorm ι Bᵀ := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  rw [← det_submatrix_equiv_self e, submatrix_mul A B e f e f.bijective,
    MatrixAlgebra.det_mul_eq_sum_minors, map_sum]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun S _ ↦ ?_
  let s := MatrixAlgebra.enumSubset S
  have hA := nnnorm_det_submatrix_le_maximalMinorNorm ι (A.submatrix e id) (f ∘ s)
  have hB := nnnorm_det_submatrix_le_maximalMinorNorm ι (Bᵀ.submatrix e id) (f ∘ s)
  rw [maximalMinorNorm_submatrix_equiv] at hA hB
  have h_transpose :
      (B.submatrix f e).submatrix s id = ((Bᵀ.submatrix e id).submatrix id (f ∘ s))ᵀ := rfl
  rw [h_transpose, det_transpose, map_mul, nnnorm_mul, mul_comm]
  exact mul_le_mul' hA hB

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

/-- Restricting the columns only removes candidates from the maximal minor norm. -/
lemma maximalMinorNorm_submatrix_cols_le (ι : F →+* K) [Fintype J']
    (A : Matrix I J F) (c : J' → J) : maximalMinorNorm ι (A.submatrix id c) ≤ maximalMinorNorm ι A := by
  refine Finset.sup_le fun e _ ↦ ?_
  exact nnnorm_det_submatrix_le_maximalMinorNorm ι A (c ∘ e)

variable [IsUltrametricDist K] in
/-- A row restriction of an invertible square matrix has a nonzero maximal minor. -/
private lemma maximalMinorNorm_rowRestriction_ne_zero (ι : F →+* K)
    {I' : Type*} [Fintype I'] [DecidableEq I'] {A : Matrix I I F}
    (hA : A.det ≠ 0) (e : I' ↪ I) : maximalMinorNorm ι (A.submatrix e id) ≠ 0 := by
  have h_mul : A.submatrix e id * (A⁻¹).submatrix id e = 1 := by
    rw [← submatrix_mul A A⁻¹ e id e Function.bijective_id,
      mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA), submatrix_one_embedding]
  intro h
  have h_le := nnnorm_det_mul_le_maximalMinorNorm ι (A.submatrix e id) ((A⁻¹).submatrix id e)
  simp [h_mul, h] at h_le

variable [IsUltrametricDist K] in
/-- Stacking two families of rows bounds the maximal minor norm by the product
of their respective maximal minor norms. -/
lemma maximalMinorNorm_fromRows_le (ι : F →+* K)
    {I' : Type*} [Fintype I'] [DecidableEq I'] (A : Matrix I J F) (B : Matrix I' J F) :
    maximalMinorNorm ι (fromRows A B) ≤ maximalMinorNorm ι A * maximalMinorNorm ι B := by
  by_cases hA : maximalMinorNorm ι A = 0
  · refine Finset.sup_le fun e _ ↦ ?_
    by_cases h_det : ((fromRows A B).submatrix id e).det = 0
    · simp [h_det, hA]
    · let rows : I ↪ I ⊕ I' := ⟨Sum.inl, Sum.inl_injective⟩
      have h_rows := maximalMinorNorm_rowRestriction_ne_zero ι h_det rows
      have h_sub : ((fromRows A B).submatrix id e).submatrix rows id =
          A.submatrix id e := rfl
      rw [h_sub] at h_rows
      have h_le : maximalMinorNorm ι (A.submatrix id e) ≤ 0 :=
        (maximalMinorNorm_submatrix_cols_le ι A e).trans_eq hA
      exact (h_rows (le_antisymm h_le zero_le)).elim
  by_cases hB : maximalMinorNorm ι B = 0
  · refine Finset.sup_le fun e _ ↦ ?_
    by_cases h_det : ((fromRows A B).submatrix id e).det = 0
    · simp [h_det, hB]
    · let rows : I' ↪ I ⊕ I' := ⟨Sum.inr, Sum.inr_injective⟩
      have h_rows := maximalMinorNorm_rowRestriction_ne_zero ι h_det rows
      have h_sub : ((fromRows A B).submatrix id e).submatrix rows id =
          B.submatrix id e := rfl
      rw [h_sub] at h_rows
      have h_le : maximalMinorNorm ι (B.submatrix id e) ≤ 0 :=
        (maximalMinorNorm_submatrix_cols_le ι B e).trans_eq hB
      exact (h_rows (le_antisymm h_le zero_le)).elim
  obtain ⟨U, hU, hu⟩ := exists_rows_with_det_mul_maximalMinorNorm_eq_one ι hA
  obtain ⟨V, hV, hv⟩ := exists_rows_with_det_mul_maximalMinorNorm_eq_one ι hB
  have h_int : maximalMinorNorm ι (fromBlocks U 0 0 V * fromRows A B) ≤ 1 := by
    simp only [fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, zero_add]
    exact maximalMinorNorm_le_one ι fun i j ↦ Sum.recOn i (fun x ↦ hU x j) (fun x ↦ hV x j)
  rw [maximalMinorNorm_mul_left, det_fromBlocks_zero₂₁, map_mul, nnnorm_mul] at h_int
  have h_norm : ‖ι U.det‖₊ * ‖ι V.det‖₊ * (maximalMinorNorm ι A * maximalMinorNorm ι B) = 1 := by
    calc _ = (‖ι U.det‖₊ * maximalMinorNorm ι A) *
        (‖ι V.det‖₊ * maximalMinorNorm ι B) := by ac_rfl
      _ = 1 := by rw [hu, hv, one_mul]
  have h_pos : 0 < ‖ι U.det‖₊ * ‖ι V.det‖₊ := by
    by_contra! h
    rw [le_antisymm h zero_le, zero_mul] at h_norm
    exact zero_ne_one h_norm
  exact (mul_le_mul_iff_right₀ h_pos).mp (h_int.trans_eq h_norm.symm)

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

/-- Reindexing rows and columns independently changes a determinant only by a sign,
whose norm under the homomorphism is one. -/
lemma nnnorm_det_submatrix_equivs (ι : F →+* K)
    {I' : Type*} [Fintype I'] [DecidableEq I'] (A : Matrix I I F) (r c : I' ≃ I) :
    ‖ι (A.submatrix r c).det‖₊ = ‖ι A.det‖₊ := by
  have h : A.submatrix r c = (A.submatrix c c).submatrix (r.trans c.symm) id := by
    ext i j
    simp
  rw [h, det_permute, det_submatrix_equiv_self, map_mul, nnnorm_mul]
  obtain h_sign | h_sign := Int.units_eq_one_or (Equiv.Perm.sign (r.trans c.symm))
  · simp [h_sign]
  · simp [h_sign]

/-- The empty family has exactly one maximal minor, of norm one. -/
lemma maximalMinorNorm_of_isEmpty (ι : F →+* K) [IsEmpty I] (A : Matrix I J F) :
    maximalMinorNorm ι A = 1 := by
  apply le_antisymm
  · exact Finset.sup_le fun e _ ↦ by simp [det_isEmpty]
  · simpa only [det_isEmpty, map_one, nnnorm_one] using
      nnnorm_det_submatrix_le_maximalMinorNorm ι A (fun i ↦ isEmptyElim i)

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

/-- Adjoin identity columns at the unused rows to realize any minor of a row subfamily
as a maximal minor of the augmented matrix. -/
lemma maximalMinorNorm_submatrix_rows_le_allMinorNorm (ι : F →+* K)
    {I' : Type*} [Fintype I'] [DecidableEq I'] (A : Matrix I J F) (r : I' ↪ I) :
    maximalMinorNorm ι (A.submatrix r id) ≤ allMinorNorm ι A := by
  classical
  let Rest := {i : I // i ∉ Set.range r}
  let rows : I' ⊕ Rest ≃ I :=
    (r.toEquivRange.sumCongr (.refl _)).trans (Equiv.sumCompl fun i : I ↦ i ∈ Set.range r)
  have h_inl (i : I') : rows (.inl i) = r i := rfl
  have h_inr (i : Rest) : rows (.inr i) = i := rfl
  refine Finset.sup_le fun c _ ↦ ?_
  let cols : I' ⊕ Rest → I ⊕ J := Sum.elim (Sum.inr ∘ c) (Sum.inl ∘ Subtype.val)
  let B := fromCols (1 : Matrix I I F) A
  have h_matrix : B.submatrix rows cols =
      fromBlocks (A.submatrix r c) 0 (A.submatrix (Subtype.val : Rest → I) c) 1 := by
    ext (i | i) (j | j)
    · simp [B, cols, h_inl]
    · have h_ne : r i ≠ j := fun h ↦ j.2 ⟨i, h⟩
      simp [B, cols, h_inl, h_ne]
    · simp [B, cols, h_inr]
    · have h_eq : (i : I) = (j : I) ↔ i = j := Subtype.coe_injective.eq_iff
      simp [B, cols, h_inr, Matrix.one_apply, h_eq]
  calc
    _ = ‖ι (B.submatrix rows cols).det‖₊ := by
      rw [h_matrix, det_fromBlocks_zero₁₂, det_one, mul_one]
      rfl
    _ = ‖ι (B.submatrix id (cols ∘ rows.symm)).det‖₊ := by
      have h : B.submatrix rows cols =
          (B.submatrix id (cols ∘ rows.symm)).submatrix rows rows := by ext; simp
      rw [h, det_submatrix_equiv_self]
    _ ≤ _ := nnnorm_det_submatrix_le_maximalMinorNorm ι B (cols ∘ rows.symm)

omit [Fintype J] in
/-- A nonzero maximal minor of the matrix with identity columns adjoined is, up to
a sign, a minor on the remaining rows and the selected original columns. -/
private lemma exists_submatrix_norm_eq_of_augmented_minor_ne_zero (ι : F →+* K)
    (A : Matrix I J F) (e : I → I ⊕ J)
    (h_ne : ((fromCols (1 : Matrix I I F) A).submatrix id e).det ≠ 0) :
    ∃ (n : ℕ) (r : Fin n ↪ I) (c : Fin n → J),
      ‖ι ((fromCols (1 : Matrix I I F) A).submatrix id e).det‖₊ =
        ‖ι (A.submatrix r c).det‖₊ := by
  classical
  let B := (fromCols (1 : Matrix I I F) A).submatrix id e
  have h_e : Function.Injective e := by
    intro i j h_eq
    by_contra h_neq
    exact h_ne (det_zero_of_column_eq h_neq (fun k ↦ by simp [h_eq]))
  let p (i : I) : Prop := (e i).isLeft
  let Left := { i // p i }
  let Right := { i // ¬ p i }
  let colLeft (i : Left) : I := Equiv.sumIsLeft ⟨e i.1, i.2⟩
  let colRight (i : Right) : J :=
    Equiv.sumIsRight ⟨e i.1, by
      have hn := i.2
      cases h : e i.1 <;> simp_all [p]⟩
  have h_left (i : Left) : e i.1 = .inl (colLeft i) := by
    exact (congrArg Subtype.val (Equiv.sumIsLeft.symm_apply_apply ⟨e i.1, i.2⟩)).symm
  have h_right (i : Right) : e i.1 = .inr (colRight i) := by
    have h_isRight : (e i.1).isRight := by
      have hn := i.2
      cases h : e i.1 <;> simp_all [p]
    exact (congrArg Subtype.val (Equiv.sumIsRight.symm_apply_apply ⟨e i.1, h_isRight⟩)).symm
  let f : Left ↪ I := ⟨colLeft, fun i j h ↦
    Subtype.ext (h_e ((h_left i).trans (by rw [h, ← h_left j])))⟩
  let Rest := {i : I // i ∉ Set.range f}
  let rows : Left ⊕ Rest ≃ I :=
    (f.toEquivRange.sumCongr (.refl _)).trans (Equiv.sumCompl fun i : I ↦ i ∈ Set.range f)
  let cols : Left ⊕ Right ≃ I := Equiv.sumCompl p
  have h_card := (Fintype.card_congr cols).trans (Fintype.card_congr rows).symm
  simp only [Fintype.card_sum] at h_card
  let g : Right ≃ Rest := Fintype.equivOfCardEq (Nat.add_left_cancel h_card)
  let rows' : Left ⊕ Right ≃ I := ((Equiv.refl Left).sumCongr g).trans rows
  let r : Right ↪ I := g.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hA : B.submatrix rows' cols =
      fromBlocks (1 : Matrix Left Left F) (A.submatrix f colRight) 0 (A.submatrix r colRight) := by
    have h_r₁ (i : Left) : rows' (.inl i) = f i := rfl
    have h_r₂ (i : Right) : rows' (.inr i) = r i := rfl
    have h_c₁ (j : Left) : e (cols (.inl j)) = .inl (f j) := h_left j
    have h_c₂ (j : Right) : e (cols (.inr j)) = .inr (colRight j) := h_right j
    ext (i | i) (j | j)
    · simp [B, h_r₁, h_c₁, Matrix.one_apply, f.injective.eq_iff]
    · simp [B, h_r₁, h_c₂]
    · have h_ne : r i ≠ f j := fun h ↦ (g i).2 ⟨j, h.symm⟩
      simp [B, h_r₂, h_c₁, h_ne]
    · simp [B, h_r₂, h_c₂]
  let reindex := (Fintype.equivFin Right).symm
  refine ⟨Fintype.card Right, reindex.toEmbedding.trans r, colRight ∘ reindex, ?_⟩
  calc
    _ = ‖ι (det (B.submatrix rows' cols))‖₊ := (nnnorm_det_submatrix_equivs ι B rows' cols).symm
    _ = ‖ι (A.submatrix r colRight).det‖₊ := by
      rw [hA, det_fromBlocks_zero₂₁, det_one, one_mul]
    _ = _ := congrArg (fun a : F ↦ ‖ι a‖₊)
      (det_submatrix_equiv_self reindex (A.submatrix r colRight)).symm

/-- Some subfamily and some selection of its columns realize the all-minor norm.
The row set may be empty. -/
lemma exists_submatrix_norm_eq_allMinorNorm (ι : F →+* K) (A : Matrix I J F) :
    ∃ (n : ℕ) (r : Fin n ↪ I) (c : Fin n → J),
      ‖ι (A.submatrix r c).det‖₊ = allMinorNorm ι A := by
  have h_pos := zero_lt_one.trans_le (one_le_allMinorNorm ι A)
  obtain ⟨e, he⟩ := exists_maximalMinorNorm_eq ι h_pos.ne'
  have h_ne : ((fromCols (1 : Matrix I I F) A).submatrix id e).det ≠ 0 :=
    fun h_zero ↦ h_pos.ne' (by simpa only [h_zero, map_zero, nnnorm_zero, allMinorNorm] using he.symm)
  obtain ⟨n, r, c, h_eq⟩ := exists_submatrix_norm_eq_of_augmented_minor_ne_zero ι A e h_ne
  exact ⟨n, r, c, h_eq.symm.trans he⟩

variable [IsUltrametricDist K] in
/-- An integral rectangular operation on rows can use any subfamily of the original rows,
so its maximal minor norm is bounded by the original all-minor norm. -/
lemma maximalMinorNorm_mul_left_le_allMinorNorm (ι : F →+* K)
    {I' : Type*} [Fintype I'] [DecidableEq I'] {U : Matrix I' I F}
    (hU : ∀ i j, ‖ι (U i j)‖ ≤ 1) (A : Matrix I J F) :
    maximalMinorNorm ι (U * A) ≤ allMinorNorm ι A := by
  refine Finset.sup_le fun e _ ↦ ?_
  rw [submatrix_mul U A id id e Function.bijective_id, submatrix_id_id]
  have h_bound : maximalMinorNorm ι (A.submatrix id e)ᵀ ≤ allMinorNorm ι A := by
    refine Finset.sup_le fun r _ ↦ ?_
    have h_transpose : ((A.submatrix id e)ᵀ.submatrix id r) = (A.submatrix r e)ᵀ := rfl
    rw [h_transpose, det_transpose]
    by_cases h_inj : Function.Injective r
    · exact (nnnorm_det_submatrix_le_maximalMinorNorm ι (A.submatrix r id) e).trans
        (maximalMinorNorm_submatrix_rows_le_allMinorNorm ι A ⟨r, h_inj⟩)
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, r i = r j ∧ i ≠ j := by simpa [Function.Injective] using h_inj
      have h_zero : (A.submatrix r e).det = 0 := det_zero_of_row_eq hne (by funext k; simp [hij])
      simp [h_zero]
  calc _ ≤ maximalMinorNorm ι U * maximalMinorNorm ι (A.submatrix id e)ᵀ :=
        nnnorm_det_mul_le_maximalMinorNorm ι U (A.submatrix id e)
    _ ≤ 1 * allMinorNorm ι A := mul_le_mul_of_nonneg (maximalMinorNorm_le_one ι hU) h_bound zero_le zero_le
    _ = _ := one_mul _

variable [IsUltrametricDist K] in
/-- Independent rows have a nonzero maximal minor. A left inverse of the transpose
gives an identity matrix to which the Cauchy–Binet bound applies. -/
lemma maximalMinorNorm_ne_zero_of_linearIndependent_rows (ι : F →+* K)
    {A : Matrix I J F} (hA : LinearIndependent F A.row) : maximalMinorNorm ι A ≠ 0 := by
  classical
  have h_comb : Aᵀ.mulVecLin = Fintype.linearCombination F A.row := by
    apply LinearMap.ext
    intro v
    funext j
    rw [Fintype.linearCombination_apply, Finset.sum_apply, Matrix.mulVecLin_transpose,
      Matrix.vecMulLinear_apply]
    simp only [Matrix.vecMul, dotProduct, Matrix.row, Pi.smul_apply, smul_eq_mul]
  have h_inj : Function.Injective Aᵀ.mulVecLin := by
    rw [h_comb]
    exact linearIndependent_iff_injective_fintypeLinearCombination.1 hA
  obtain ⟨f, hf⟩ := Aᵀ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h_inj)
  let B := (LinearMap.toMatrix' f)ᵀ
  have h_mul : A * B = 1 := by
    apply Matrix.transpose_injective
    simp only [B, transpose_mul, transpose_transpose, transpose_one]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hf
  intro h_zero
  have h := nnnorm_det_mul_le_maximalMinorNorm ι A B
  simp [h_mul, h_zero] at h

end Matrix
