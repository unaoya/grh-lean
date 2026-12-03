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

* `New.Data.toPoly_stackedDetProdCoords` identifies the polynomial of the coordinate vector.
* `New.Data.weylNormSq_comp_eval_stackedDetProdCoords_le` bounds the norm after specialisation.

## Relation to the literature

Source: undetermined.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

/-!
## The polynomial map ζ

The polynomial P_V, which is `SchurModule.Rows.stackedDetProd` for the constant rows at `j`, `i` and `Y`, is
a product of determinants det(𝖼; X z). Each has `2 m` constant rows `𝖼` stacked over rows of
variables, one row for each index in `D.FirstFactorIndex j`.
-/

section LineCoordinates

open Matrix MvPolynomial Rows Fintype «GL» ComplexOrder Norms.L2Operator Complex Matrix.Module
open Finset hiding map

variable {P : Parameters} {D : Data P}

/-- Let μ⁺ be the diagram with `(untwistedDescentPair j).colsPlus τ h` columns of height `h` at the
infinite place `τ`, from the data of the `j`-th theta lift of `D`. The set `DetIndex j τ`, which
indexes the determinants at `τ`, has one element for each column of μ⁺: its cardinality is the sum
of the column counts over the heights below the rank `card (FirstFactorIndex j)` of V″. -/
lemma card_detIndex_eq_sum (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) =
      ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h := by
  -- The weight is `D.reducedHalfGap` at the height `D.posRank j` and vanishes beyond.
  have h_lt : D.posRank j < Fintype.card (FirstFactorIndex j) := by
    grind [card_sum, Fintype.card_fin, card_rowIndex, targetParameter_eq]
  have h_zero : ∀ h ≥ D.posRank j + 1, (untwistedDescentPair j).colsPlus τ h = 0 := by
    grind [descentPair]
  have h_top : (untwistedDescentPair j).colsPlus τ (D.posRank j) = D.reducedHalfGap := by
    grind [descentPair, reducedHalfGap, targetParameter_eq]
  calc Fintype.card (DetIndex j τ)
    _ = ∑ h ∈ range (D.posRank j), (untwistedDescentPair j).colsPlus τ h + D.reducedHalfGap := by
        simp [← sum_range]
    _ = ∑ h ∈ range (D.posRank j + 1), (untwistedDescentPair j).colsPlus τ h := by
        rw [sum_range_succ, h_top]
    _ = ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h :=
        (eventually_constant_sum h_zero h_lt).symm

/-- The number of determinants at the infinite place `τ` is at most `natB + offWeight + Δ + m Δ`:
`D.natB` is the weight b at the b-places as a natural number, `D.offWeight` the weight at the other
places, and Δ = `D.gap` = 2 r⁸ the gap of the data. -/
lemma card_detIndex_le (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) ≤ D.natB + D.offWeight + D.gap + D.m * D.gap := by
  -- By `card_detIndex_add_firstFactorCharExp` the count is at most the weight `D.liftWeight j τ`,
  -- and `j ≤ m`.
  have h_mul : j * D.gap ≤ D.m * D.gap := mul_le_mul_left j.2.2 D.gap
  grind [card_detIndex_add_firstFactorCharExp j τ, D.weight_le_natB_add_offWeight τ]

/-- The number `card (DetIndex j τ)` of determinants at the infinite place `τ` is the number of
columns of μ⁺. This is the sum of `(untwistedDescentPair j).colsPlus τ h` over heights
`h < card (FirstFactorIndex j)`. It is at most `D.natB + D.offWeight + D.gap + D.m * D.gap`. -/
lemma card_detIndex (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) =
        ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h ∧
      Fintype.card (DetIndex j τ) ≤ D.natB + D.offWeight + D.gap + D.m * D.gap :=
  ⟨card_detIndex_eq_sum j τ, card_detIndex_le j τ⟩

/-- Let `Z` have the `2 m + card (FirstFactorIndex j)` rows of a determinant det(𝖼; X z) at `j`, and
as columns the last `D.posRank j - h ≤ j` of the `D.posRank j` positive indices of W_j and the
indices `AddedIndex j` of W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m}, at most `12 m + 1` columns in all. If its
entries are at most `M ^ 4`, for the integers `m = D.m` and `M = D.M` of the data, the product of
the squared lengths of its columns is at most `(M ^ 9) ^ (12 m + 1)`. -/
lemma prod_sum_norm_sq_le_M_pow (j : D.LiftIndex) {h : ℕ} (h_rest : D.posRank j - h ≤ j)
    {Z : Matrix (Fin (2 * D.m) ⊕ FirstFactorIndex j) (Fin (D.posRank j - h) ⊕ AddedIndex j) ℂ}
    (hZ : ∀ (a : Fin (2 * D.m) ⊕ FirstFactorIndex j) (b : Fin (D.posRank j - h) ⊕ AddedIndex j),
      ‖Z a b‖ ≤ D.M ^ 4) :
    ∏ b : Fin (D.posRank j - h) ⊕ AddedIndex j,
      ∑ a : Fin (2 * D.m) ⊕ FirstFactorIndex j, ‖Z a b‖ ^ 2 ≤
      (↑(D.M ^ 9) : ℝ) ^ (12 * D.m + 1) := by
  have h_rows : card (Fin (2 * D.m) ⊕ FirstFactorIndex j) = D.r + 11 * D.m + 1 := by
    grind [card_sum, Fintype.card_fin, card_rowIndex]
  have h_cols : card (Fin (D.posRank j - h) ⊕ AddedIndex j) ≤ 12 * D.m + 1 := by
    grind [card_sum, Fintype.card_fin]
  -- Each column has squared length at most `(r + 11 m + 1) M ^ 8 ≤ M ^ 9`.
  have h_col (b : Fin (D.posRank j - h) ⊕ AddedIndex j) :
      ∑ a, ‖Z a b‖ ^ 2 ≤ (D.M ^ 9 : ℝ) := calc
    _ ≤ ∑ _a : Fin (2 * D.m) ⊕ FirstFactorIndex j, (D.M ^ 4 : ℝ) ^ 2 :=
        sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ a b) 2
    _ = (D.r + 11 * D.m + 1 : ℕ) * (D.M ^ 4 : ℝ) ^ 2 := by
        rw [sum_const, card_univ, h_rows, nsmul_eq_mul]
    _ ≤ D.M ^ 9 := D.le_of_hasLogBound
  refine (prod_le_prod₀ (fun b _ ↦ by positivity) fun b _ ↦ h_col b).trans ?_
  simpa using pow_le_pow_right₀ (D.le_of_hasLogBound : (1 : ℝ) ≤ D.M ^ 9) h_cols

/-- The entries that a specialisation by `z` and `φ` puts into the determinants have norm at most
`M ^ 4`, where `M = D.M`. -/
structure IsSmallSpecialization (j : D.LiftIndex) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (φ : ℂ →+* ℂ) (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) : Prop where
  /-- `φ` of every conjugate of an entry of `Y` has norm at most `M ^ 4`. -/
  norm_entry_le (τ : D.Φ) (a b : D.FlatIndex) : ‖φ (Φ τ (Y a b))‖ ≤ D.M ^ 4
  /-- `φ` of every value of `z` has norm at most `M ^ 4`. -/
  norm_value_le (x : D.Φ × FirstFactorIndex j × AddedIndex j) : ‖φ (z x)‖ ≤ D.M ^ 4

/-- Let `l` be a column of μ⁺ and `h` its height. The factor `stackedDet` for `l` is the determinant
of the constant rows `constantRows j i Y τ l` stacked over rows of variables, with `posEquiv j`
matching rows and columns; `inFirstCols` reads it as a polynomial in the first r₊ columns X with
coefficients in the others, z. Specialised by `z` and `φ`, it is the polynomial of a vector whose
weight is one column of height `h` at `τ`, and the squared norm of this vector is at most
`(M ^ 9) ^ (12 m + 1)` if the values of `φ` at the conjugates of the entries of `Y` and at the
values of `z` are at most `M ^ 4`. -/
lemma hasWeightNormSqLeIf_stackedDet (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) (τ : D.Φ) (l : DetIndex j τ) {h : ℕ}
    (h_height : Sum.elim
      (fun x : Σ a : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ a) ↦ (x.fst : ℕ))
      (fun _ : Fin D.reducedHalfGap ↦ D.posRank j) l = h) :
    HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (Pi.single τ (Pi.single h 1))
      (.map (φ.comp (eval z)) (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j))))
      (↑(D.M ^ 9) ^ (12 * D.m + 1)) := by
  classical
  -- Clear the columns of `X` after the first `h` by their unit rows, and apply
  -- `completedColumnCoeffs_spec` to the cleared matrix.
  have h_le : h ≤ D.posRank j := by cases l <;> grind [descentPair]
  have h_rest : D.posRank j - h ≤ j := by
    cases l <;> grind [Fin, Sigma, descentPair, targetParameter_eq]
  have h_lt : h < card (FirstFactorIndex j) := by
    grind [card_sum, Fintype.card_fin, card_rowIndex, targetParameter_eq]
  -- `colSplit` splits off the first `h` columns; `Z` is the rest after clearing.
  let firstCols : Fin (D.posRank j) ≃ Fin h ⊕ Fin (D.posRank j - h) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h_le))).symm
  let colSplit : Fin (D.posRank j) ⊕ AddedIndex j ≃ Fin h ⊕ Fin (D.posRank j - h) ⊕ AddedIndex j :=
    (firstCols.sumCongr (.refl _)).trans (.sumAssoc ..)
  let Z : Matrix (Fin (2 * D.m) ⊕ FirstFactorIndex j) (Fin (D.posRank j - h) ⊕ AddedIndex j) ℂ :=
    of fun a b ↦
      φ ((constantRows j i Y τ l).fromRows (fromCols 0 (of fun u c ↦ z (τ, u, c))) a
        (colSplit.symm (.inr b)))
  have h_clear (x : (Σ _ : D.Φ, FirstFactorIndex j) × ℕ → ℂ) :
      eval x (MvPolynomial.map (φ.comp (eval z))
        (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j)))) =
      (((fromRows 0 (of fun u (c : Fin h) ↦ x (⟨τ, u⟩, c))).fromCols Z).submatrix id
        ((posEquiv j).trans colSplit)).det := by
    simp [stackedDet, AlgHom.map_det, RingHom.map_det]
    -- The two matrices differ by the unipotent factor (1 0; T 1), where T holds the cleared
    -- variables: it adds multiples of the upper rows.
    let T : Matrix (FirstFactorIndex j) (Fin (2 * D.m)) ℂ :=
      of fun u a ↦ if h + a < D.posRank j then x (⟨τ, u⟩, h + a) else 0
    refine det_eq_of_eq_det_one_mul (fromBlocks 1 0 T 1) (by simp)
      (ext fun a ↦ ((posEquiv j).trans colSplit).forall_congr_left.mpr ?_)
    -- Compare entries, by the kind of the factor and of the row.
    cases l <;> cases a
    all_goals
      simp [T, Z, Matrix.one_apply, ↓ Matrix.mul_apply, constantRows_inl_apply, constantRows_inr,
        constantRowUnitColumn, fromCols_map] at h_height ⊢
      simp +contextual [colSplit, firstCols, inFirstCols, h_height, Fin.cast]
    · -- an upper row vanishes in the first `h` columns
      lia
    · -- in a cleared column the sum over the upper rows has a single nonzero term
      intro b
      have hb_lt : (b : ℕ) < 2 * D.m := by grind
      have hb_pos : h + b < D.posRank j := by lia
      rw [Fintype.sum_eq_single ⟨b, hb_lt⟩]
      · simp [hb_pos]
      · intro a ha
        simp [Ne.symm (Fin.val_ne_of_ne ha)]
    · -- if `h = posRank j` there is no cleared column
      lia
  let ξ := completedColumnCoeffs τ ((posEquiv j).trans colSplit) Z
  obtain ⟨h_eval, h_norm⟩ := completedColumnCoeffs_spec τ h_lt
    ((posEquiv j).trans colSplit) Z
  refine ⟨ξ, funext fun x ↦ by rw [h_eval, h_clear], ?_⟩
  rintro ⟨hY_small, hz_small⟩
  have h_unit (k : Σ k : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ k))
      (a : Fin (2 * D.m)) (b : Fin (D.posRank j) ⊕ AddedIndex j) :
      ‖φ (constantRows j i Y τ (.inl k) a b)‖ ≤ D.M ^ 4 := by
    rw [constantRows_inl_apply, Matrix.one_apply]
    split
    · simp [NeZero.one_le, one_le_pow₀]
    · simp
  have hZ : ∀ a b, ‖Z a b‖ ≤ D.M ^ 4 := by
    -- Each entry is a unit row entry, an entry of `Y`, a value of `z` or zero.
    cases l <;> simp [Z, colSplit, firstCols, h_unit, hY_small, hz_small, constantRows_inr]
  exact h_norm.trans (prod_sum_norm_sq_le_M_pow j h_rest hZ)

/-- At the `j`-th lift, take the product of the determinants of the constant rows
`constantRows j i Y` stacked over variables with rows `FirstFactorIndex j`, as a polynomial in the
first `D.posRank j` columns. Specialise the columns on `AddedIndex j` by `z` and apply `φ`. The
result is the polynomial of a vector of weight μ⁺, the diagram with
`(untwistedDescentPair j).colsPlus τ h` columns of height `h` at `τ`, whose squared norm is at most
`(M ^ 9) ^ ((12 m + 1) N)` if the specialised entries of `Y` and `z` are at most `M ^ 4`. Here `i`
chooses the rows of `Y`, `M = D.M`, and `N` is the total number of determinants over all places. -/
lemma hasWeightNormSqLeIf_stackedDetProd (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) :
    HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (untwistedDescentPair j).colsPlus
      (.map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))))
      (↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ))) := by
  -- `stackedDetProd` is a product of determinants; `HasWeightNormSqLeIf.prod` adds their weights
  -- and multiplies the bounds.
  let height (τ : D.Φ) : DetIndex j τ → ℕ := Sum.elim (fun x ↦ (x.fst : ℕ)) fun _ ↦ D.posRank j
  have h_factors : HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (∑ τ, ∑ l, Pi.single τ (Pi.single (height τ l) 1))
      (∏ τ, ∏ l,
        .map (φ.comp (eval z)) (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j))))
      (∏ τ : D.Φ, ∏ _l : DetIndex j τ, ↑(D.M ^ 9) ^ (12 * D.m + 1)) :=
    .prod fun τ _ ↦ .prod fun l _ ↦ hasWeightNormSqLeIf_stackedDet j i Y φ z τ l rfl
  -- The columns of all the factors together make up the diagram
  -- `(untwistedDescentPair j).colsPlus`.
  have h_weight : (∑ τ : D.Φ, ∑ l : DetIndex j τ, Pi.single τ (Pi.single (height τ l) 1)) =
      (untwistedDescentPair j).colsPlus := by
    -- Below `posRank j` a height occurs once for each such column; at `posRank j` it occurs
    -- `reducedHalfGap` times, which is the column count of the descent pair there.
    simp [height, funext_iff, Fintype.sum_sigma, sum_fin_eq_sum_range, ← mem_range,
      sum_add_distrib, Pi.single_apply]
    grind [descentPair, reducedHalfGap, targetParameter_eq]
  rw [h_weight] at h_factors
  simpa [stackedDetProd, map_prod, mul_sum, ← prod_pow_eq_pow_sum, pow_mul] using h_factors

/-- Take the product of the determinants of the constant rows `constantRows j i Y`, some of them
rows of the matrix `Y` chosen by `i`, stacked over rows of variables. Its coordinates in the first
`D.posRank j` columns of variables form the vector `stackedDetProdCoords j i Y` of polynomials in
the other columns. Give these other variables the values `z` and apply the ring map `φ`. If the
product becomes the polynomial (`toPoly`) of a vector `ξ`, then the vector of coordinates becomes
`ξ`. -/
lemma comp_eval_stackedDetProdCoords_eq_of_toPoly_eq (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {φ : ℂ →+* ℂ}
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    {ξ : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hξ : toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus ξ =
      .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)))) :
    φ ∘ eval z ∘ stackedDetProdCoords j i Y = ξ := by
  -- Coordinates commute with `φ` and with evaluation at `z`, and those of the polynomial of `ξ`
  -- are `ξ`.
  simp [funext_iff, stackedDetProdCoords_apply, firstColsCoord, map_fockPairing, MvPolynomial.map_map, ← hξ]

/-- Specialise the coordinates `stackedDetProdCoords j i Y` by values `z` for the remaining
variables and a ring map `φ`. The polynomial of the result is the specialised product of
determinants. -/
lemma toPoly_comp_eval_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) :
    toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
        (φ ∘ eval z ∘ stackedDetProdCoords j i Y) =
      .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))) := by
  obtain ⟨ξ, hξ, -⟩ := hasWeightNormSqLeIf_stackedDetProd j i Y φ z
  rw [comp_eval_stackedDetProdCoords_eq_of_toPoly_eq j i Y hξ, hξ]

/-- Specialise the coordinates `stackedDetProdCoords j i Y` by values `z` for the remaining
variables and a ring map `φ`. Suppose `φ` of every image `Φ τ (Y a b)` of an entry of `Y` and of
every value `z x` has norm at most `M ^ 4`. Then the squared norm `weylNormSq` of the result is at
most `(M ^ 9) ^ ((12 m + 1) · ∑ τ, card (DetIndex j τ))`. -/
lemma weylNormSq_comp_eval_stackedDetProdCoords_le (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {φ : ℂ →+* ℂ}
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    (hY_small : ∀ (τ : D.Φ) (a b : D.FlatIndex), ‖φ (Φ τ (Y a b))‖ ≤ D.M ^ 4)
    (hz_small : ∀ x : D.Φ × FirstFactorIndex j × AddedIndex j, ‖φ (z x)‖ ≤ D.M ^ 4) :
    weylNormSq (φ ∘ eval z ∘ stackedDetProdCoords j i Y) ≤
      ↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ)) := by
  obtain ⟨ξ, hξ, h_norm⟩ := hasWeightNormSqLeIf_stackedDetProd j i Y φ z
  rw [comp_eval_stackedDetProdCoords_eq_of_toPoly_eq j i Y hξ]
  exact h_norm ⟨hY_small, hz_small⟩

/-- Take the product of the determinants of the constant rows `constantRows j i Y`, some of them
rows of the matrix `Y` chosen by `i`, stacked over rows of variables (`stackedDetProd`). Read it as
a polynomial in the first `D.posRank j` columns of variables, with coefficients polynomials in the
other columns (`inFirstCols`). It is the polynomial (`toPoly`) of its vector of coordinates
`stackedDetProdCoords j i Y`, of weight `(untwistedDescentPair j).colsPlus`. -/
lemma toPoly_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
      (stackedDetProdCoords j i Y) =
      inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)) := by
  -- Compare coefficients at every point `z`, using `toPoly_comp_eval_stackedDetProdCoords` for the
  -- identity of `ℂ`.
  refine MvPolynomial.ext _ _ fun d ↦ MvPolynomial.funext fun z ↦ ?_
  have h_spec : toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
      (eval z ∘ stackedDetProdCoords j i Y) =
      MvPolynomial.map (eval z) (inFirstCols
        (stackedDetProd (posEquiv j) (constantRows j i Y))) := by
    simpa using toPoly_comp_eval_stackedDetProdCoords j i Y (RingHom.id ℂ) z
  rw [← coeff_map, ← coeff_map, map_toPoly, h_spec]

end LineCoordinates

end New.Data

end
