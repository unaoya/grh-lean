module

public import New.LowerBound.ComparisonGeometry.LineCoordinateData
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylNormBounds
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SingleColumnWeylCoefficients

/-!
# Polynomial and norm of the line coordinates

The coordinates of the determinant product in the Weyl basis are polynomials in the
variables of the added columns. Specialising those variables gives a vector whose squared
Weyl norm is bounded by the size of the entries in the determinants.

## Main results

* `Exchange.toPoly_stackedDetProdCoords_of_targetParameter` identifies the polynomial of the coordinate vector.
* `Exchange.sqrt_weylNormSq_zsmul_comp_eval_stackedDetProdCoords_le` bounds the norm after specialisation.

## Relation to the literature

Source: undetermined.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (positiveColumnEquiv constantRowUnitColumn)

open _root_.Exchange (FlatIndex FirstFactorIndex AddedIndex)

noncomputable section

open Matrix MvPolynomial Rows Fintype in
/-- Clear the selected variable columns using their upper unit rows. At full height,
the upper part of the retained columns vanishes and no variables need clearing. -/
lemma Exchange.eval_inFirstCols_stackedDet_eq_det_cleared
    {Φ N : Type} [Fintype N] [DecidableEq N]
    {m j p h : ℕ} (h_le : h ≤ p) (h_rest : p - h ≤ 2 * m)
    (τ : Φ) (η : Matrix (Fin (2 * m)) (Fin p ⊕ AddedIndex m j) ℂ)
    (h_rows : (∃ k : Fin p, (k : ℕ) = h ∧ ∀ a b,
        η a b = (1 : Matrix _ _ ℂ) b (constantRowUnitColumn m j p k a)) ∨
      (h = p ∧ ∀ (a : Fin (2 * m)) (b : Fin p), η a (.inl b) = 0))
    (order : Fin (2 * m) ⊕ N ≃ Fin p ⊕ AddedIndex m j)
    (φ : ℂ →+* ℂ) (z : Φ × N × AddedIndex m j → ℂ)
    (x : (Σ _ : Φ, N) × ℕ → ℂ) :
    let firstCols : Fin p ≃ Fin h ⊕ Fin (p - h) :=
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h_le))).symm
    let colSplit : Fin p ⊕ AddedIndex m j ≃ Fin h ⊕ Fin (p - h) ⊕ AddedIndex m j :=
      (firstCols.sumCongr (.refl _)).trans (.sumAssoc ..)
    let Z : Matrix (Fin (2 * m) ⊕ N) (Fin (p - h) ⊕ AddedIndex m j) ℂ :=
      Matrix.of fun a b ↦
        φ (η.fromRows (fromCols 0 (Matrix.of fun u c ↦ z (τ, u, c))) a (colSplit.symm (.inr b)))
    eval x (MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDet τ η order))) =
      (((fromRows 0 (Matrix.of fun u (c : Fin h) ↦ x (⟨τ, u⟩, c))).fromCols Z).submatrix id
        (order.trans colSplit)).det := by
  classical
  intro firstCols colSplit Z
  simp [stackedDet, AlgHom.map_det, RingHom.map_det]
  let T : Matrix N (Fin (2 * m)) ℂ :=
    Matrix.of fun u a ↦ if h + a < p then x (⟨τ, u⟩, h + a) else 0
  refine det_eq_of_eq_det_one_mul (fromBlocks 1 0 T 1) (by simp)
    (ext fun a ↦ (order.trans colSplit).forall_congr_left.mpr ?_)
  rcases h_rows with ⟨k, hk, hη⟩ | ⟨hp, hη⟩
  · cases a
    all_goals
      simp [T, Z, Matrix.one_apply, ↓ Matrix.mul_apply, hη, constantRowUnitColumn]
      simp +contextual [colSplit, firstCols, inFirstCols, hk, Fin.cast]
    · lia
    · intro b
      have hb_lt : (b : ℕ) < 2 * m := b.isLt.trans_le h_rest
      have hb_pos : h + b < p := by lia
      rw [Fintype.sum_eq_single ⟨b, hb_lt⟩]
      · simp [hb_pos]
      · intro a ha
        simp [Ne.symm (Fin.val_ne_of_ne ha)]
  · subst h
    cases a
    all_goals
      simp [T, Z, Matrix.one_apply, ↓ Matrix.mul_apply]
      simp +contextual [colSplit, firstCols, inFirstCols, Fin.cast]
    · exact hη _
    · exact fun b ↦ Fin.elim0 (Fin.cast (Nat.sub_self p) b)

open Matrix MvPolynomial Rows Fintype in
/-- Evaluating the remaining variables and applying a ring map commutes with taking
the Weyl coordinates in the first columns. -/
lemma Exchange.comp_eval_stackedDetProdCoords_eq_of_toPoly_eq
    {Φ A N L : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {r : ℕ} {ι : Φ → Type} [∀ τ, Fintype (ι τ)]
    (κ : Φ → ℕ → ℕ) (order : A ⊕ N ≃ Fin r ⊕ L)
    (rows : ∀ τ, ι τ → Matrix A (Fin r ⊕ L) ℂ)
    {φ : ℂ →+* ℂ} {z : Φ × N × L → ℂ} {ξ : WeylIndex N κ → ℂ}
    (hξ : toPoly (fun _ : Φ ↦ N) κ ξ =
      MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDetProd order rows))) :
    φ ∘ eval z ∘ Exchange.stackedDetProdCoords κ order rows = ξ := by
  simp [funext_iff, Exchange.stackedDetProdCoords, firstColsCoord, map_fockPairing,
    MvPolynomial.map_map, ← hξ]

open Matrix MvPolynomial Rows Fintype in
/-- The hook scale contributes its square to the specialized squared Weyl norm.
The bound on the number of determinants extends the original norm bound. -/
lemma Exchange.sqrt_weylNormSq_zsmul_comp_eval_stackedDetProdCoords_le
    {Φ A N L : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {r : ℕ} {ι : Φ → Type} [∀ τ, Fintype (ι τ)]
    (κ : Φ → ℕ → ℕ) (order : A ⊕ N ≃ Fin r ⊕ L)
    (rows : ∀ τ, ι τ → Matrix A (Fin r ⊕ L) ℂ)
    (H : ℤ) (σ : ℂ ≃+* ℂ) (z : Φ × N × L → ℂ)
    {R : ℝ} (hR : 1 ≤ R) (w : ℕ) {q : ℕ} (hq : ∑ τ, card (ι τ) ≤ q)
    {small : Prop}
    (h_weight : HasWeightNormSqLeIf (n := N) small κ
      (MvPolynomial.map (σ.toRingHom.comp (eval z)) (inFirstCols (stackedDetProd order rows)))
      (R ^ (w * ∑ τ, card (ι τ)))) (h_small : small) :
    √(weylNormSq (σ ∘ eval z ∘ (H • Exchange.stackedDetProdCoords κ order rows))) ≤
      √((H : ℝ) ^ 2 * R ^ (w * q)) := by
  obtain ⟨ξ, hξ, h_norm⟩ := h_weight
  let v := Exchange.stackedDetProdCoords κ order rows
  have h_eval : σ ∘ eval z ∘ v = ξ :=
    Exchange.comp_eval_stackedDetProdCoords_eq_of_toPoly_eq κ order rows hξ
  have h_scaled : eval z ∘ (H • v) = (H : ℂ) • eval z ∘ v := by
    simp [funext_iff]
  refine Real.sqrt_le_sqrt ?_
  rw [h_scaled, weylNormSq_comp_smul, h_eval]
  have h_bound := (h_norm h_small).trans (pow_le_pow_right₀ hR (Nat.mul_le_mul_left w hq))
  simpa using mul_le_mul_of_nonneg_left h_bound (sq_nonneg ‖σ (H : ℂ)‖)

open Finset Fintype in
/-- The product of the squared column lengths is bounded by the corresponding
power of the squared entry bound times the number of rows. -/
lemma Matrix.prod_sum_norm_sq_le_of_entries
    {A B : Type} [Fintype A] [Fintype B] (Z : Matrix A B ℂ)
    {R : ℝ} (hZ : ∀ a b, ‖Z a b‖ ≤ R) :
    (∏ b, ∑ a, ‖Z a b‖ ^ 2) ≤ ((card A : ℝ) * R ^ 2) ^ card B := by
  calc
    _ ≤ ∏ _b : B, ((card A : ℝ) * R ^ 2) := by
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun b _ ↦ ?_
      calc
        _ ≤ ∑ _a : A, R ^ 2 := sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ a b) 2
        _ = _ := by simp
    _ = _ := by simp

open Matrix MvPolynomial Rows Fintype in
/-- The cleared determinant has the weight of one column. The entry bound controls
the squared lengths of its remaining columns and hence its squared Weyl norm. -/
lemma Exchange.hasWeightNormSqLeIf_stackedDet_of_bounded_entries
    {Φ N : Type} [Fintype Φ] [DecidableEq Φ] [Fintype N] [DecidableEq N]
    {m j p h : ℕ} (h_le : h ≤ p) (h_rest : p - h ≤ 2 * m) (h_lt : h < card N)
    (τ : Φ) (η : Matrix (Fin (2 * m)) (Fin p ⊕ AddedIndex m j) ℂ)
    (h_rows : (∃ k : Fin p, (k : ℕ) = h ∧ ∀ a b,
        η a b = (1 : Matrix _ _ ℂ) b (constantRowUnitColumn m j p k a)) ∨
      (h = p ∧ ∀ (a : Fin (2 * m)) (b : Fin p), η a (.inl b) = 0))
    (order : Fin (2 * m) ⊕ N ≃ Fin p ⊕ AddedIndex m j)
    (φ : ℂ →+* ℂ) (z : Φ × N × AddedIndex m j → ℂ)
    {small : Prop} {R B : ℝ} (hR : 0 ≤ R)
    (h_bound : ((card (Fin (2 * m) ⊕ N) : ℝ) * R ^ 2) ^
      card (Fin (p - h) ⊕ AddedIndex m j) ≤ B)
    (h_entries : small → ∀ a b, ‖φ (η a b)‖ ≤ R)
    (h_values : small → ∀ v, ‖φ (z v)‖ ≤ R) :
    HasWeightNormSqLeIf (n := N) small (Pi.single τ (Pi.single h 1))
      (MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDet τ η order))) B := by
  classical
  let firstCols : Fin p ≃ Fin h ⊕ Fin (p - h) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h_le))).symm
  let colSplit : Fin p ⊕ AddedIndex m j ≃ Fin h ⊕ Fin (p - h) ⊕ AddedIndex m j :=
    (firstCols.sumCongr (.refl _)).trans (.sumAssoc ..)
  let Z : Matrix (Fin (2 * m) ⊕ N) (Fin (p - h) ⊕ AddedIndex m j) ℂ :=
    Matrix.of fun a b ↦
      φ (η.fromRows (fromCols 0 (Matrix.of fun u c ↦ z (τ, u, c))) a (colSplit.symm (.inr b)))
  obtain ⟨h_eval, h_norm⟩ := completedColumnCoeffs_spec τ h_lt (order.trans colSplit) Z
  have h_eval_det := Exchange.eval_inFirstCols_stackedDet_eq_det_cleared h_le h_rest τ η h_rows order φ z
  refine ⟨completedColumnCoeffs τ (order.trans colSplit) Z, funext fun x ↦ by
    rw [h_eval, h_eval_det], fun hs ↦ ?_⟩
  have hZ (a b) : ‖Z a b‖ ≤ R := by
    cases a <;> cases hc : colSplit.symm (.inr b) <;>
      simp [Z, hc, h_entries hs, h_values hs, hR]
  exact h_norm.trans ((Matrix.prod_sum_norm_sq_le_of_entries Z hZ).trans h_bound)

open Matrix MvPolynomial Rows Fintype NumberField in
/-- Unit rows and selected basis rows meet the same determinant estimate:
the unit entries are bounded by one, and the other entries come from the chosen matrix. -/
lemma Exchange.hasWeightNormSqLeIf_stackedDet_of_constantRows
    {E N : Type} [Field E] [CMType E] [Fintype N] [DecidableEq N]
    {m j p extra h : ℕ} (cols : NumberField.InfinitePlace E → ℕ → ℕ)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (τ : NumberField.InfinitePlace E)
    (l : DetIndex (fun q : Fin p ↦ cols τ q) extra)
    (h_height : l.elim (fun q ↦ (q.fst : ℕ)) (fun _ ↦ p) = h)
    (h_rest : p - h ≤ 2 * m) (h_lt : h < card N)
    (order : Fin (2 * m) ⊕ N ≃ Fin p ⊕ AddedIndex m j)
    (φ : ℂ →+* ℂ) (z : NumberField.InfinitePlace E × N × AddedIndex m j → ℂ)
    {small : Prop} {R B : ℝ} (hR : 1 ≤ R)
    (h_bound : ((card (Fin (2 * m) ⊕ N) : ℝ) * R ^ 2) ^
      card (Fin (p - h) ⊕ AddedIndex m j) ≤ B)
    (h_entries : small → ∀ a b, ‖φ (Φ τ (Y a b))‖ ≤ R)
    (h_values : small → ∀ v, ‖φ (z v)‖ ≤ R) :
    HasWeightNormSqLeIf (n := N) small (Pi.single τ (Pi.single h 1))
      (MvPolynomial.map (φ.comp (eval z))
        (inFirstCols (stackedDet τ (constantRows m j p cols rows Y τ l) order))) B := by
  classical
  have h_le : h ≤ p := by
    rw [← h_height]
    cases l with
    | inl q => exact q.1.isLt.le
    | inr q => exact le_rfl
  refine hasWeightNormSqLeIf_stackedDet_of_bounded_entries h_le h_rest h_lt τ _ ?_
    order φ z (zero_le_one.trans hR) h_bound ?_ h_values
  · cases l with
    | inl q =>
        exact Or.inl ⟨q.1, h_height, constantRows_inl_apply m j p cols rows Y τ q⟩
    | inr q =>
        exact Or.inr ⟨h_height.symm, fun a b ↦ by simp [constantRows_inr]⟩
  · intro hs a b
    cases l with
    | inl q =>
        rw [constantRows_inl_apply, Matrix.one_apply]
        split
        · simpa using hR
        · simp [zero_le_one.trans hR]
    | inr q =>
        rcases b with b | b | b | b | b <;>
          simp [constantRows_inr, h_entries hs, zero_le_one.trans hR]

open Finset in
/-- The single-column weights count the original columns below `p` and the extra columns
at `p`. -/
lemma Exchange.sum_detIndex_single_height
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] (p extra : ℕ) (cols : Φ → ℕ → ℕ) :
    (∑ τ : Φ, ∑ l : DetIndex (fun h : Fin p ↦ cols τ h) extra,
      Pi.single τ (Pi.single (l.elim (fun h ↦ (h.1 : ℕ)) (fun _ ↦ p)) 1)) =
      fun τ h ↦ if h < p then cols τ h else if h = p then extra else 0 := by
  classical
  let height (σ : Φ) (l : DetIndex (fun i : Fin p ↦ cols σ i) extra) : ℕ :=
    l.elim (fun i ↦ (i.1 : ℕ)) (fun _ ↦ p)
  change (∑ σ : Φ, ∑ l : DetIndex (fun i : Fin p ↦ cols σ i) extra,
    Pi.single σ (Pi.single (height σ l) 1)) = _
  funext τ h
  rw [Finset.sum_apply, Finset.sum_apply]
  have h_place (σ : Φ) :
      (∑ l : DetIndex (fun i : Fin p ↦ cols σ i) extra,
        (Pi.single σ (Pi.single (height σ l) 1) : Φ → ℕ → ℕ)) τ h =
        if τ = σ then ∑ l : DetIndex (fun i : Fin p ↦ cols σ i) extra,
          if h = height σ l then 1 else 0 else 0 := by
    by_cases h_eq : τ = σ <;> simp [Finset.sum_apply, Pi.single_apply, h_eq]
  simp_rw [h_place]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), Fintype.sum_sum_type]
  simp only [height, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma]
  by_cases h_lt : h < p
  · rw [Fintype.sum_eq_single ⟨h, h_lt⟩]
    · simp [h_lt, Nat.ne_of_lt h_lt]
    · intro i hi
      have h_ne : h ≠ (i : ℕ) := fun e ↦ hi (Fin.ext e.symm)
      simp [h_ne]
  · have h_ne (i : Fin p) : h ≠ (i : ℕ) := fun e ↦ h_lt (e.symm ▸ i.isLt)
    simp only [h_ne, ite_false, sum_const_zero, zero_add, h_lt]
    by_cases h_eq : h = p <;> simp [h_eq]

/-- Before the initial rank, adjacent target entries differ by at most one,
so truncating them at any cutting value leaves no columns. -/
lemma Exchange.colsPlus_eq_zero_before_initialRank
    {k weight gap h : ℕ} (cut : ℤ) (hh : h + 1 < k) :
    (targetParameterAt k weight gap (h - 1) -
      (targetParameterAt k weight gap h ⊔ cut) - 1).toNat = 0 := by
  have h_prev : h - 1 + 1 < k := by omega
  rw [targetParameterAt_eq k weight gap (h - 1), ite_eq_left h_prev,
    targetParameterAt_eq k weight gap h, ite_eq_left hh]
  have h_cut : (k / 2 - 1 - h : ℤ) ≤ (k / 2 - 1 - h : ℤ) ⊔ cut := le_sup_left
  omega

/-- The lower support of the diagram bounds the number of remaining columns to the left. -/
lemma Exchange.detIndex_height_sub_le_stage_of_columns_zero
    {k j extra : ℕ} {cols : Fin (positiveRankAt k j) → ℕ}
    (h_zero : ∀ q : Fin (positiveRankAt k j), (q : ℕ) + 1 < k → cols q = 0) (l : DetIndex cols extra) :
    positiveRankAt k j - l.elim (fun q ↦ (q.fst : ℕ)) (fun _ ↦ positiveRankAt k j) ≤ j := by
  rcases l with q | q
  · have h_ge : k ≤ (q.1 : ℕ) + 1 := by
      refine Nat.le_of_not_gt fun hlt ↦ ?_
      have h_positive : 0 < cols q.1 := Nat.zero_lt_of_lt q.2.isLt
      exact h_positive.ne' (h_zero q.1 hlt)
    simp only [Sum.elim_inl, positiveRankAt]
    omega
  · simp

open Matrix MvPolynomial Rows Fintype NumberField in
/-- Vanishing below the initial rank bounds the number of active columns in the
specialized determinant, and hence the exponent in its norm estimate. -/
lemma Exchange.hasWeightNormSqLeIf_stackedDet_of_columnSupport
    {E N : Type} [Field E] [CMType E] [Fintype N] [DecidableEq N]
    {m j k extra h width : ℕ} (cols : NumberField.InfinitePlace E → ℕ → ℕ)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (τ : NumberField.InfinitePlace E)
    (l : DetIndex (fun q : Fin (positiveRankAt k j) ↦ cols τ q) extra)
    (h_height : l.elim (fun q ↦ (q.fst : ℕ)) (fun _ ↦ positiveRankAt k j) = h)
    (h_support : ∀ q : Fin (positiveRankAt k j), (q : ℕ) + 1 < k → cols τ q = 0)
    (h_step : j ≤ 2 * m) (h_rank : positiveRankAt k j < card N)
    (order : Fin (2 * m) ⊕ N ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (φ : ℂ →+* ℂ) (z : NumberField.InfinitePlace E × N × AddedIndex m j → ℂ)
    {small : Prop} {R C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    (h_rowBound : (card (Fin (2 * m) ⊕ N) : ℝ) * R ^ 2 ≤ C)
    (h_width : j + card (AddedIndex m j) ≤ width)
    (h_entries : small → ∀ a b, ‖φ (Φ τ (Y a b))‖ ≤ R)
    (h_values : small → ∀ v, ‖φ (z v)‖ ≤ R) :
    HasWeightNormSqLeIf (n := N) small (Pi.single τ (Pi.single h 1))
      (MvPolynomial.map (φ.comp (eval z))
        (inFirstCols (stackedDet τ (constantRows m j (positiveRankAt k j) cols rows Y τ l) order)))
      (C ^ width) := by
  have h_rest : positiveRankAt k j - h ≤ j := by
    rw [← h_height]
    exact detIndex_height_sub_le_stage_of_columns_zero h_support l
  have h_height_le : h ≤ positiveRankAt k j := by
    rw [← h_height]
    cases l with
    | inl q => exact q.1.isLt.le
    | inr q => exact le_rfl
  refine hasWeightNormSqLeIf_stackedDet_of_constantRows cols rows Y τ l h_height
    (h_rest.trans h_step) (h_height_le.trans_lt h_rank) order φ z hR ?_ h_entries h_values
  have h_card : card (Fin (positiveRankAt k j - h) ⊕ AddedIndex m j) ≤ width := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.add_le_add_right h_rest _).trans h_width
  exact (pow_le_pow_left₀ (by positivity) h_rowBound _).trans (pow_le_pow_right₀ hC h_card)

/-- At the positive rank the column count is the reduced half gap. At larger heights
both target entries are below the cutting value, so there are no columns. -/
lemma Exchange.colsPlus_atOrAbove_positiveRank
    {k t gap j weight h : ℕ} (hk : 0 < k) (hj : 0 < j) (ht : Odd t)
    (hh : positiveRankAt k j ≤ h) :
    (targetParameterAt k weight gap (h - 1) -
      (targetParameterAt k weight gap h ⊔ ((t : ℤ) / 2 - liftWeightAt weight gap j)) - 1).toNat =
      if h = positiveRankAt k j then gap - (t + 1) / 2 else 0 := by
  have h_below (i : ℕ) (hi : positiveRankAt k j ≤ i) :
      targetParameterAt k weight gap i ≤ (t : ℤ) / 2 - liftWeightAt weight gap j := by
    have h_gap := targetParameterAt_add_liftWeightAt_le_neg_halfGap (weight := weight) (halfGap := gap) hk hi
    omega
  rw [sup_eq_right.mpr (h_below h hh)]
  split_ifs with h_eq
  · subst h
    simp only [positiveRankAt]
    have h_tail : ¬(k + j - 1 - 1 + 1 < k) := by omega
    have h_idx : k + j - 1 - 1 + 2 - k = j := by omega
    rw [targetParameterAt_eq, ite_eq_right h_tail, h_idx]
    obtain ⟨u, hu⟩ := ht
    omega
  · have h_prev := h_below (h - 1) (by omega)
    omega

open Finset Fintype in
/-- The determinant indices count the target-parameter columns up to any height
above the positive rank. -/
lemma Exchange.card_detIndex_eq_sum_of_targetParameter
    {k t gap j weight upper : ℕ} (hk : 0 < k) (hj : 0 < j) (ht : Odd t)
    (h_rank : positiveRankAt k j < upper) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (targetParameterAt k weight gap (h - 1) -
      (targetParameterAt k weight gap h ⊔ ((t : ℤ) / 2 - liftWeightAt weight gap j)) - 1).toNat
    Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (gap - (t + 1) / 2)) =
      ∑ h ∈ Finset.range upper, cols h := by
  intro p cols
  have h_cols (h : ℕ) (hh : p ≤ h) :
      cols h = if h = p then gap - (t + 1) / 2 else 0 :=
    Exchange.colsPlus_atOrAbove_positiveRank hk hj ht hh
  have h_top : cols p = gap - (t + 1) / 2 :=
    (h_cols p le_rfl).trans (ite_eq_left rfl)
  have h_zero (h : ℕ) (hh : p + 1 ≤ h) : cols h = 0 :=
    (h_cols h (by omega)).trans (ite_eq_right (by omega))
  calc
    Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (gap - (t + 1) / 2)) =
        ∑ h ∈ range p, cols h + (gap - (t + 1) / 2) := by
      simp [← sum_range]
    _ = ∑ h ∈ range (p + 1), cols h := by rw [sum_range_succ, h_top]
    _ = ∑ h ∈ range upper, cols h := (eventually_constant_sum h_zero h_rank).symm

open Matrix MvPolynomial Rows Fintype Finset in
/-- The product adds the single-column weights of the determinant factors and
multiplies their norm bounds after evaluation of the remaining variables. -/
lemma Exchange.hasWeightNormSqLeIf_stackedDetProd_of_factors
    {Φ A N L : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {r : ℕ} {ι : Φ → Type} [∀ τ, Fintype (ι τ)]
    (order : A ⊕ N ≃ Fin r ⊕ L) (rows : ∀ τ, ι τ → Matrix A (Fin r ⊕ L) ℂ)
    (height : ∀ τ, ι τ → ℕ) (φ : ℂ →+* ℂ) (z : Φ × N × L → ℂ)
    {small : Prop} {B : ℝ}
    (h_factors : ∀ τ i, HasWeightNormSqLeIf (n := N) small
      (Pi.single τ (Pi.single (height τ i) 1))
      (MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDet τ (rows τ i) order))) B) :
    HasWeightNormSqLeIf (n := N) small
      (∑ τ, ∑ i, Pi.single τ (Pi.single (height τ i) 1))
      (MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDetProd order rows)))
      (B ^ (∑ τ, card (ι τ))) := by
  have h_product := HasWeightNormSqLeIf.prod (s := univ) fun (τ : Φ) _ ↦
    HasWeightNormSqLeIf.prod (s := univ) fun (i : ι τ) _ ↦ h_factors τ i
  simpa [stackedDetProd, map_prod, ← prod_pow_eq_pow_sum] using h_product

open Matrix MvPolynomial Rows Fintype Finset in
/-- When the determinant indices exhaust a diagram, the product has exactly that weight
and the norm bound from all factors. -/
lemma Exchange.hasWeightNormSqLeIf_stackedDetProd_of_detIndex
    {Φ A N L : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {p extra : ℕ}
    (cols : Φ → ℕ → ℕ) (order : A ⊕ N ≃ Fin p ⊕ L)
    (rows : ∀ τ, DetIndex (fun h : Fin p ↦ cols τ h) extra → Matrix A (Fin p ⊕ L) ℂ)
    (φ : ℂ →+* ℂ) (z : Φ × N × L → ℂ) {small : Prop} {B : ℝ}
    (h_cols : ∀ τ h, p ≤ h → cols τ h = if h = p then extra else 0)
    (h_factors : ∀ τ l, HasWeightNormSqLeIf (n := N) small
      (Pi.single τ (Pi.single (l.elim (fun h ↦ (h.1 : ℕ)) (fun _ ↦ p)) 1))
      (MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDet τ (rows τ l) order))) B) :
    HasWeightNormSqLeIf (n := N) small cols
      (MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDetProd order rows)))
      (B ^ (∑ τ : Φ, card (DetIndex (fun h : Fin p ↦ cols τ h) extra))) := by
  have h_product := hasWeightNormSqLeIf_stackedDetProd_of_factors order rows
    (fun _ l ↦ l.elim (fun h ↦ (h.1 : ℕ)) (fun _ ↦ p)) φ z h_factors
  rw [sum_detIndex_single_height p extra cols] at h_product
  have h_weight : (fun τ h ↦ if h < p then cols τ h else if h = p then extra else 0) = cols := by
    funext τ h
    by_cases hh : h < p
    · exact ite_eq_left hh
    · rw [ite_eq_right hh, h_cols τ h (Nat.le_of_not_lt hh)]
  rwa [h_weight] at h_product

open Matrix MvPolynomial Rows Fintype in
/-- The determinant product for the target-parameter columns has a bound in
terms of the sizes of the specialized entries and remaining columns. -/
lemma Exchange.hasWeightNormSqLeIf_stackedDetProd_of_targetParameter
    {E N : Type} [Field E] [CMType E] [Fintype N] [DecidableEq N]
    {m j k t halfGap width : ℕ} (weight : NumberField.InfinitePlace E → ℕ)
    (rows : NumberField.InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E)
    (order : Fin (2 * m) ⊕ N ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (φ : ℂ →+* ℂ) (z : NumberField.InfinitePlace E × N × AddedIndex m j → ℂ)
    (R C : ℝ) (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card N) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (h_entries : (card (Fin (2 * m) ⊕ N) : ℝ) * R ^ 2 ≤ C)
    (h_width : j + card (AddedIndex m j) ≤ width) :
    let p := positiveRankAt k j
    let extra := halfGap - (t + 1) / 2
    let cols (τ : NumberField.InfinitePlace E) (h : ℕ) :=
      (targetParameterAt k (weight τ) halfGap (h - 1) -
        (targetParameterAt k (weight τ) halfGap h ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat
    HasWeightNormSqLeIf (n := N)
      ((∀ (τ : NumberField.InfinitePlace E) a b, ‖φ (Φ τ (Y a b))‖ ≤ R) ∧
        (∀ x, ‖φ (z x)‖ ≤ R)) cols
      (MvPolynomial.map (φ.comp (eval z)) (inFirstCols (stackedDetProd order
        (Exchange.constantRows m j p cols rows Y))))
      (C ^ (width * ∑ τ : NumberField.InfinitePlace E, card (DetIndex (fun h : Fin p ↦ cols τ h) extra))) := by
  intro p extra cols
  simpa only [pow_mul] using
    Exchange.hasWeightNormSqLeIf_stackedDetProd_of_detIndex (extra := extra) cols order
      (Exchange.constantRows m j p cols rows Y) φ z
      (fun τ _ hh ↦ Exchange.colsPlus_atOrAbove_positiveRank (weight := weight τ) (gap := halfGap) hk hj ht hh)
      (fun τ l ↦ Exchange.hasWeightNormSqLeIf_stackedDet_of_columnSupport cols rows Y τ l rfl
        (fun q hq ↦ Exchange.colsPlus_eq_zero_before_initialRank
          (weight := weight τ) (gap := halfGap) ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j) hq)
        h_step h_rank order φ z hR hC h_entries h_width (fun h ↦ h.1 τ) (fun h ↦ h.2))

open Matrix MvPolynomial Rows Fintype in
/-- For the target-parameter columns, the Weyl coordinates recover the determinant product
as a polynomial in the first columns over the polynomial ring of the added columns. -/
lemma Exchange.toPoly_stackedDetProdCoords_of_targetParameter
    {E N : Type} [Field E] [CMType E] [Fintype N] [DecidableEq N]
    {m j k t halfGap : ℕ} (weight : NumberField.InfinitePlace E → ℕ)
    (rows : NumberField.InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E)
    (order : Fin (2 * m) ⊕ N ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card N) :
    let p := positiveRankAt k j
    let cols (τ : NumberField.InfinitePlace E) (h : ℕ) :=
      (targetParameterAt k (weight τ) halfGap (h - 1) -
        (targetParameterAt k (weight τ) halfGap h ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat
    let M := Exchange.constantRows m j p cols rows Y
    toPoly (fun _ : NumberField.InfinitePlace E ↦ N) cols (Exchange.stackedDetProdCoords cols order M) =
      inFirstCols (stackedDetProd order M) := by
  classical
  intro p cols M
  refine MvPolynomial.ext _ _ fun d ↦ MvPolynomial.funext fun z ↦ ?_
  let C : ℝ := max 1 (card (Fin (2 * m) ⊕ N) : ℝ)
  have hC : 1 ≤ C := le_max_left _ _
  have h_size : (card (Fin (2 * m) ⊕ N) : ℝ) * (1 : ℝ) ^ 2 ≤ C := by
    simpa only [one_pow, mul_one] using (le_max_right 1 (card (Fin (2 * m) ⊕ N) : ℝ))
  obtain ⟨ξ, hξ, -⟩ :=
    Exchange.hasWeightNormSqLeIf_stackedDetProd_of_targetParameter weight rows Y order
      (RingHom.id ℂ) z 1 C hk hj ht h_step h_rank le_rfl hC h_size le_rfl
  have h_coords := Exchange.comp_eval_stackedDetProdCoords_eq_of_toPoly_eq _ _ _ hξ
  have h_spec : toPoly (fun _ : NumberField.InfinitePlace E ↦ N) cols
      (eval z ∘ Exchange.stackedDetProdCoords cols order M) =
      MvPolynomial.map (eval z) (inFirstCols (stackedDetProd order M)) := by
    simpa using (congrArg (toPoly _ _) h_coords).trans hξ
  rw [← coeff_map, ← coeff_map, map_toPoly, h_spec]

/-! ## Standard data -/

namespace New.Data

/-!
## The polynomial map ζ

The polynomial P_V, which is `SchurModule.Rows.stackedDetProd` for the constant rows at `j`, `i` and `Y`, is
a product of determinants det(𝖼; X z). Each has `2 m` constant rows `𝖼` stacked over rows of
variables, one row for each index in `(FirstFactorIndex D.RowIndex D.m j)`.
-/

section LineCoordinates

open Matrix MvPolynomial Rows Fintype «GL» ComplexOrder Norms.L2Operator Complex Matrix.Module
open Finset hiding map

variable {P : Parameters} {D : Data P}

/-- Let μ⁺ be the diagram with `(untwistedDescentPair j).colsPlus τ h` columns of height `h` at the
infinite place `τ`, from the data of the `j`-th theta lift of `D`. The set `DetIndex j τ`, which
indexes the determinants at `τ`, has one element for each column of μ⁺: its cardinality is the sum
of the column counts over the heights below the rank `card (FirstFactorIndex D.RowIndex D.m j)` of V″. -/
lemma card_detIndex_eq_sum (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) =
      ∑ h ∈ range (Fintype.card (FirstFactorIndex D.RowIndex D.m j)), (untwistedDescentPair j).colsPlus τ h := by
  refine Exchange.card_detIndex_eq_sum_of_targetParameter
    (weight := D.weight τ) (gap := D.halfGap) D.k_pos j.property.1 D.t_odd ?_
  rw [Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex]
  have h_rank := D.r_add_one
  have h_stage := j.2.2
  change D.k + (j : ℕ) - 1 < D.r + 9 * D.m + 1
  omega

/-- The number of determinants at the infinite place `τ` is at most `natB + offWeight + Δ + m Δ`:
`D.natB` is the weight b at the b-places as a natural number, `D.offWeight` the weight at the other
places, and Δ = `D.gap` = 2 r⁸ the gap of the data. -/
lemma card_detIndex_le (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) ≤ D.natB + D.offWeight + D.gap + D.m * D.gap := by
  have h_count := Exchange.card_detIndex_le_of_weight_le (t := D.t)
    D.k_pos j.property.1 D.k_even D.k_add_t_add_one_le_halfGap
    j.property.2 (D.weight_le_natB_add_offWeight τ)
  refine h_count.trans ?_
  calc
    liftWeightAt (D.natB + D.offWeight) D.halfGap D.m =
        D.natB + D.offWeight + D.halfGap + D.m * D.gap := by
      simp only [liftWeightAt, shiftedWeightAt, Data.gap]
      ring
    _ ≤ _ := by
      have h_half : D.halfGap ≤ D.gap := by unfold Data.gap; omega
      omega

end LineCoordinates

end New.Data

end
