module

public import New.LowerBound.ComparisonGeometry.LineCoordinates

/-!
# Degree and coefficient integrality of the line coordinates

Scaling the variables in the added columns gives the degree. The hook number of the
complementary diagram clears the denominators over each subring containing the entries
used in the constant rows.

## Main results

* `Exchange.stackedDetProdCoords_zsmul_isHomogeneous` gives the degree of each scaled coordinate.
* `Exchange.hookNumber_zsmul_stackedDetProdCoords_mem_range_of_targetParameter` gives its coefficient ring.
* `New.Data.stackedMinorDegree_le` and `New.Data.stackedMinorDenominator_bounds` bound the degree and
  the denominator.

## Relation to the literature

Source: undetermined.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (positiveColumnEquiv)

open _root_.Exchange (FlatIndex FirstFactorIndex AddedIndex)

noncomputable section

namespace AutomorphicForm.GL

open Matrix MvPolynomial Fintype SchurModule.GL Complex Matrix.Module
open Finset hiding map

/-- If the polynomial of a Weyl vector has coefficients over a subring, the hook
number of the complementary diagram clears the coordinate denominators. -/
lemma hookNumber_dual_smul_mem_range_of_toPoly_mem_range
    {Φ X R : Type} [Fintype Φ] [DecidableEq Φ] [CommRing R]
    {n : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    {κ κ' : Φ → ℕ → ℕ}
    (hκ : ∀ τ, ∀ h ∈ Finset.Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (A : Subring R) (v : WeylIndexFamily n κ → MvPolynomial X R)
    (hv : toPoly n κ v ∈ (map (σ := (Σ τ, n τ) × ℕ) (map (σ := X) A.subtype)).range)
    (l : WeylIndexFamily n κ) :
    (hookNumber κ' (rankAt n) • v l) ∈ (map A.subtype).range := by
  classical
  obtain ⟨F, hF⟩ := hv
  have h_coord (k : WeylIndexFamily n κ) :
      (weylGramOver *ᵥ v) k ∈ (map A.subtype).range := by
    refine coord_mem_of_coeff_mem (map A.subtype).range.toAddSubgroup 0
      (f := map (map A.subtype) F) ?_ (by simp [coeff_map]) k
    rw [hF, ← nablaCombination_weylGramOver_mulVec]
    simp [detPow, Fintype.linearCombination_apply]
  obtain ⟨B, hB⟩ := exists_weylGram_mul_eq_hookNumber_dual_smul hκ
  have h_left : Bᵀ * weylGram n κ = hookNumber κ' (rankAt n) • 1 := by
    simpa only [transpose_mul, weylGram_isSymm.eq, transpose_smul, transpose_one] using
      congrArg Matrix.transpose hB
  have h_scaled :
      Bᵀ.map (Int.cast : ℤ → MvPolynomial X R) *ᵥ (weylGramOver *ᵥ v) =
        hookNumber κ' (rankAt n) • v := by
    rw [mulVec_mulVec, ← map_mul_intCast, h_left]
    funext k
    simp [Matrix.map_intCast, zsmul_eq_mul]
  have h_at := congrFun h_scaled l
  rw [Pi.smul_apply] at h_at
  rw [← h_at, Matrix.mulVec_apply, dotProduct]
  refine sum_mem fun k _ ↦ ?_
  rw [Matrix.row_apply, Matrix.map_apply, ← zsmul_eq_mul]
  exact (map A.subtype).range.toAddSubgroup.zsmul_mem (h_coord k) _

end AutomorphicForm.GL

namespace SchurModule.Rows

open Matrix MvPolynomial
open Finset hiding map

/-- Reading a product of stacked determinants as a polynomial in the first
columns keeps its coefficients over the subring of the constant entries. -/
lemma inFirstCols_stackedDetProd_mem_range_of_entries
    {Φ a N L : Type} {p : ℕ}
    [Fintype Φ] [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {ι : Φ → Type} [∀ τ, Fintype (ι τ)]
    (e : a ⊕ N ≃ Fin p ⊕ L) (M : ∀ τ, ι τ → Matrix a (Fin p ⊕ L) ℂ)
    (A : Subring ℂ) (hA : ∀ τ k i j, M τ k i j ∈ A) :
    inFirstCols (stackedDetProd e M) ∈
      (MvPolynomial.map (MvPolynomial.map A.subtype)).range := by
  suffices stackedDetProd e M ∈
      (MvPolynomial.map (MvPolynomial.map A.subtype)).range.comap inFirstCols.toRingHom from this
  refine prod_mem fun τ _ ↦ prod_mem fun k _ ↦ IsIntMatrix.det_mem fun i j ↦ ?_
  rcases i with i | i
  · exact ⟨C (C ⟨_, hA τ k i (e j)⟩), by simp [inFirstCols]⟩
  · simp only [AlgHom.toRingHom_eq_coe, Subring.mem_comap, submatrix_apply]
    rcases e j with j | j
    · exact ⟨MvPolynomial.X (⟨τ, i⟩, j.val), by simp [inFirstCols]⟩
    · exact ⟨C (MvPolynomial.X (τ, i, j)), by simp [inFirstCols]⟩

end SchurModule.Rows

open Matrix MvPolynomial Fintype Rows in
open Finset hiding map in
/-- Scaling the variables scales each stacked determinant, and taking its coordinate
in the first columns removes the Schur degree from the total degree. -/
lemma Exchange.stackedDetProdCoords_zsmul_isHomogeneous
    {Φ A N L : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {r : ℕ} {ι : Φ → Type} [∀ τ, Fintype (ι τ)]
    (κ : Φ → ℕ → ℕ) (order : A ⊕ N ≃ Fin r ⊕ L)
    (rows : ∀ τ, ι τ → Matrix A (Fin r ⊕ L) ℂ)
    (h_count : ∀ τ, card (ι τ) = ∑ h ∈ range (card N), κ τ h)
    (H : ℤ) (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) :
    (H • Exchange.stackedDetProdCoords κ order rows l).IsHomogeneous
      (∑ τ, ∑ h ∈ range (card N), (card N - h) * κ τ h) := by
  refine isHomogeneous_iff_aeval_smul_X.2 fun c hc ↦ ?_
  let n := card N
  let v := Exchange.stackedDetProdCoords κ order rows l
  have h_schur : schur (n := fun _ ↦ N) (n' := fun _ ↦ N) κ
      (c • 1 : Φ → Matrix N N ℂ) = c ^ (∑ τ, ∑ h ∈ range n, h * κ τ h) • 1 := by
    simp [Pi.smul_def, schur_smul, prod_pow_eq_pow_sum, rankAt, n]
  have h_subst : c ^ (∑ τ, ∑ h ∈ range n, h * κ τ h) •
      aeval (fun x ↦ c • MvPolynomial.X x) v =
        c ^ (∑ τ, ∑ h ∈ range n, n * κ τ h) • v := by
    simpa [v, Exchange.stackedDetProdCoords, h_schur, h_count, -card_sum,
      prod_pow_eq_pow_sum, mul_sum, ← pow_mul, Matrix.one_apply, n] using
      twoSidedSubst_firstColsCoord (c • 1) 1
        (twoSidedSubst_stackedDetProd order rows ..) κ l
  have h_exp : ∑ τ, ∑ h ∈ range n, n * κ τ h =
      (∑ τ, ∑ h ∈ range n, h * κ τ h) + ∑ τ, ∑ h ∈ range n, (n - h) * κ τ h := by
    simp_rw [← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun τ _ ↦ sum_congr rfl fun h hh ↦ by grind
  rw [h_exp, pow_add, mul_smul] at h_subst
  have h_scale := smul_right_injective _ (pow_ne_zero _ hc) h_subst
  rw [map_zsmul, h_scale, smul_comm]

open Finset in
/-- The number of boxes in the reflected diagram controls its hook number. -/
lemma SchurModule.hookNumber_reflected_bounds
    {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : ℕ) :
    let d := ∑ τ, ∑ h ∈ range N, (N - h) * κ τ h
    0 < hookNumber (fun τ h ↦ κ τ (N - h)) (fun _ ↦ N) ∧
      hookNumber (fun τ h ↦ κ τ (N - h)) (fun _ ↦ N) ≤ ((d : ℤ) ^ d) ^ 3 := by
  intro d
  refine ⟨hookNumber_pos, hookNumber_le (sum_le_sum fun τ _ ↦ ?_)⟩
  calc
    _ ≤ ∑ h ∈ range (N + 1), h * κ τ (N - h) := by
      grw [range_mono le_self_add]
    _ = ∑ h ∈ range (N + 1), (N - h) * κ τ (N - (N - h)) := by
      rw [← sum_flip]
    _ ≤ ∑ h ∈ range N, (N - h) * κ τ h := by
      grind only [sum_range_succ]

open Finset in
/-- Bound the degree of the reflected columns by their count times a bound on
the width at every height where the column count is nonzero. -/
lemma SchurModule.reflected_degree_le_of_width
    {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N width : ℕ)
    (h_width : ∀ τ h, h < N → κ τ h ≠ 0 → N - h ≤ width) :
    (∑ τ, ∑ h ∈ range N, (N - h) * κ τ h) ≤ width * ∑ τ, ∑ h ∈ range N, κ τ h := by
  simp only [mul_sum]
  refine sum_le_sum fun τ _ ↦ sum_le_sum fun h hh ↦ ?_
  by_cases h_zero : κ τ h = 0
  · simp [h_zero]
  · exact Nat.mul_le_mul_right _ (h_width τ h (mem_range.1 hh) h_zero)

open Matrix MvPolynomial Rows Fintype NumberField in
/-- The hook number of the reflected target-parameter columns clears the
denominators of all Weyl coordinates over the subring of the constant entries. -/
lemma Exchange.hookNumber_zsmul_stackedDetProdCoords_mem_range_of_targetParameter
    {E N : Type} [Field E] [CMType E] [Fintype N] [DecidableEq N]
    {m j k t halfGap : ℕ} (weight : NumberField.InfinitePlace E → ℕ)
    (rows : NumberField.InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E)
    (order : Fin (2 * m) ⊕ N ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card N)
    (A : Subring ℂ) (hA : ∀ (τ : NumberField.InfinitePlace E) a b, Φ τ (Y a b) ∈ A) :
    let p := positiveRankAt k j
    let cols (τ : NumberField.InfinitePlace E) (h : ℕ) :=
      (targetParameterAt k (weight τ) halfGap (h - 1) -
        (targetParameterAt k (weight τ) halfGap h ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat
    let M := Exchange.constantRows m j p cols rows Y
    let H := hookNumber (fun τ h ↦ cols τ (card N - h)) (fun _ ↦ card N)
    ∀ l, (H • Exchange.stackedDetProdCoords cols order M l) ∈ (map A.subtype).range := by
  intro p cols M H l
  refine AutomorphicForm.GL.hookNumber_dual_smul_mem_range_of_toPoly_mem_range
    (κ' := fun τ h ↦ cols τ (card N - h)) (fun _ _ _ ↦ rfl) A _ ?_ l
  rw [Exchange.toPoly_stackedDetProdCoords_of_targetParameter weight rows Y order hk hj ht h_step h_rank]
  refine SchurModule.Rows.inFirstCols_stackedDetProd_mem_range_of_entries order M A ?_
  intro τ k a u
  dsimp only [M]
  rcases k with k | k
  · rw [Exchange.constantRows_inl_apply, Matrix.one_apply]
    split <;> simp
  · rcases u with u | (u | (u | u)) <;> simp [Exchange.constantRows_inr, hA]

/-! ## Standard data -/

namespace New.Data

open Matrix MvPolynomial Rows Fintype «GL» ComplexOrder Norms.L2Operator Complex Matrix.Module
open Finset hiding map

variable {P : Parameters} {D : Data P}

/-- The degree from the complementary column heights is `∑ τ, ∑ h ∈ range N, (N - h) * κ τ h` boxes, where
`N = card (FirstFactorIndex D.RowIndex D.m j)` and `κ = (untwistedDescentPair j).colsPlus`. It counts the degree in
the variables of the added columns. -/
noncomputable def stackedMinorDegree (j : D.LiftIndex) : ℕ :=
  let N := card (FirstFactorIndex D.RowIndex D.m j)
  ∑ τ, ∑ h ∈ range N, (N - h) * (untwistedDescentPair j).colsPlus τ h

/-- The hook denominator for the complementary diagram. -/
noncomputable def stackedMinorDenominator (j : D.LiftIndex) : ℤ :=
  let N := card (FirstFactorIndex D.RowIndex D.m j)
  hookNumber (fun τ h ↦ (untwistedDescentPair j).colsPlus τ (N - h)) fun _ ↦ N

/-- The degree in the added columns is at most `(10 * D.m + 1)` times the number of
determinants. This is the degree bound from `stackedMinorDegreeAndDenominator_spec`. -/
lemma stackedMinorDegree_le (j : D.LiftIndex) :
    stackedMinorDegree j ≤ (10 * D.m + 1) * ∑ τ : D.Φ, Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) := by
  simp only [stackedMinorDegree, ↓card_detIndex_eq_sum]
  refine SchurModule.reflected_degree_le_of_width _ _ _ ?_
  intro τ h _ h_nonzero
  have h_begin : D.k ≤ h + 1 := by
    refine Nat.le_of_not_gt fun h_below ↦ h_nonzero ?_
    exact Exchange.colsPlus_eq_zero_before_initialRank
      (k := D.k) (weight := D.weight τ) (gap := D.halfGap)
      ((D.t : ℤ) / 2 - D.liftWeight j τ) h_below
  rw [Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex]
  have h_rank := D.r_add_one
  omega

/-- The hook denominator is positive and at most `(d ^ d) ^ 3` for the degree `d` in the
added columns. These are the denominator bounds from `stackedMinorDegreeAndDenominator_spec`. -/
lemma stackedMinorDenominator_bounds (j : D.LiftIndex) :
    let d := stackedMinorDegree j
    0 < stackedMinorDenominator j ∧ stackedMinorDenominator j ≤ (d ^ d) ^ 3 := by
  exact SchurModule.hookNumber_reflected_bounds _ _

end New.Data

end
