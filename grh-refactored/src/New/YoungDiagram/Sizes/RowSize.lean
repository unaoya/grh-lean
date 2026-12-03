module

public import New.YoungDiagram.Sizes.RowCosts
public import New.NumberTheory.Sizes.JetSizeBound
public import New.NumberTheory.PrimeSums.PrimeSumRemainder
public import New.YoungDiagram.Indices.LiftRanks
public import New.YoungDiagram.Weights.Weights

/-!
# Sizes of the rows of the lift diagrams

The jet sizes of the rows sum to a main term from the long and short rows
and a bound for the remaining boxes.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

section

variable {P : Parameters} (D : Data P) (j : ℕ)

/-- For each `i`, the `i`-th row length of the diagram with `D.columnCount τ u` columns of each
height `u < n_{j+1}` (`MatrixAlgebra.diagramWeight`; `rankAt` gives the rank at `τ`) is row `i` of the diagram
`New.Data.liftDiagram` of lift `j + 1`. -/
lemma cast_diagramWeight_columnCount (τ : D.Φ) (i : ℕ) :
    (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) =
      D.liftDiagram j τ i := by
  rw [diagramWeight_apply, rankAt, card_X, liftDiagram_eq_sum_columnCount]

end

section RowLengths

open Nat Finset

variable {P : Parameters} (D : Data P)

/-- The main length of the long row. At an `a`-place there are `a` columns of height one;
at other places there are none. -/
def longRowMainLength (τ : D.Φ) : ℕ := D.columnCount τ 1

/-- The long row is the height-one column contribution. -/
lemma longRowMainLength_eq_firstRowExcessAt (τ : D.Φ) :
    D.longRowMainLength τ = firstRowExcessAt D.aPlaces D.a τ :=
  (D.columnCount_one τ).trans (D.firstRowExcess_eq_firstRowExcessAt τ)

/-- The main length shared by the `k` short rows at `τ`, given by the weight at that place. -/
def shortRowMainLength (τ : D.Φ) : ℕ := D.weight τ

/-- Each of the first `k` rows carries the short row length. Row zero also carries the long row
length. -/
def rowMainLength (τ : D.Φ) (i : ℕ) : ℕ :=
  (if i = 0 then D.longRowMainLength τ else 0) +
    (if i < D.k then D.shortRowMainLength τ else 0)

/-- Use the standard initial rank and the main lengths at `τ`. -/
lemma rowMainLength_eq_rowMainLengthAt (τ : D.Φ) (i : ℕ) :
    D.rowMainLength τ i = rowMainLengthAt D.k (D.longRowMainLength τ) (D.shortRowMainLength τ) i :=
  rfl

/-- The admissible data `D` give the number `m` of lifts, the rank `k` of the first space, index
sets `D.X j` of sizes `n_j = k + j (t + 1)`, and a weight `κ = D.weight` on the set `D.Φ` of
infinite places of the field `D.E`, with values at least `a / x₁`. For a place `τ` the number
`D.columnCount τ h` is the number of columns of height `h` in the highest weight at `τ` of the forms
on the definite space of rank `n_j`. Let `j < m`, and take the Young diagram at `τ` with these
columns for all `h < n_{j+1}`. Then row `i`, counted from `0`, has length at most
`D.rowMainLength τ i + D.halfGap ^ 2`. -/
lemma diagramWeight_le_rowMainLength_add_halfGap_sq {j : ℕ} (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
    diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) ≤
      D.rowMainLength τ i + D.halfGap ^ 2 := by
  have h_rows : (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) ≤
      if i = 0 then (D.columnCount τ 1 + D.liftWeight (j + 1) τ : ℤ)
      else if i < D.k then (D.liftWeight (j + 1) τ : ℤ) else (D.m * D.gap : ℕ) := by
    rw [cast_diagramWeight_columnCount, columnCount_one, Nat.cast_mul]
    exact D.liftDiagram_le τ hj i
  have h_weight : D.liftWeight (j + 1) τ ≤ D.weight τ + D.m * D.gap + D.halfGap := by
    grw [liftWeight_eq, show j + 1 ≤ D.m from hj]
  have h_k : 0 < D.k := D.k_pos
  have h_gap_le : D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  rw [rowMainLength, longRowMainLength, shortRowMainLength]
  -- In each of the three ranges of `i` the bound is linear in the four facts above.
  split_ifs at h_rows ⊢ <;> omega

end RowLengths

open Finset Real Parameters Stirling

/-- At each row, the main length and the allowance of `halfGap ^ 2` boxes together are at most
twice the long row length `D.a`. -/
lemma rowMainLength_add_halfGap_sq_le {P : Parameters} (D : Data P) (τ : D.Φ) (i : ℕ) :
    D.rowMainLength τ i + D.halfGap ^ 2 ≤ 2 * D.a := by
  have h_slack : D.natB + D.offWeight + D.halfGap ^ 2 ≤ D.a := D.nat_le_of_hasLogBound
  have h_weight : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  rw [rowMainLength, longRowMainLength, shortRowMainLength, columnCount_one, firstRowExcess]
  split_ifs <;> omega

/-- The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite
places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. The diagram at
`τ` has `D.columnCount τ h` columns of height `h`. -/
noncomputable def rowSizeSum {P : Parameters} (D : Data P) (j : ℕ) : ℝ :=
  ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
    D.jetSize (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i))

/-- The standard sum uses the ranks of `X_j` and `X_{j+1}` and the jet size of the data. -/
lemma rowSizeSum_eq_rowSizeSumAt {P : Parameters} (D : Data P) (j : ℕ) :
    D.rowSizeSum j = rowSizeSumAt (D.n j) (D.n (j + 1)) D.columnCount D.jetSize := by
  have h_rank : rankAt (fun _ : D.Φ ↦ D.X (j + 1)) = fun _ ↦ D.n (j + 1) :=
    funext fun _ ↦ D.card_X (j + 1)
  rw [rowSizeSum, rowSizeSumAt, h_rank]

lemma jetSize_zero {P : Parameters} (D : Data P) : D.jetSize 0 = 0 := by simp [jetSize]

/-- The sum of the jet sizes of the first `n_j` main row lengths, with an allowance of
`halfGap ^ 2` boxes per row at cost `c`. The term for row zero includes both the long row length
and the weight. -/
lemma sum_range_jetSize_add_eq {P : Parameters} (D : Data P) (τ : D.Φ) (j : ℕ) (c : ℝ) :
    ∑ i ∈ range (D.n j), (D.jetSize (D.rowMainLength τ i) + c * D.halfGap ^ 2) =
      D.jetSize (D.columnCount τ 1 + D.weight τ) + (D.k - 1) * D.jetSize (D.weight τ) +
        c * (D.n j * D.halfGap ^ 2) := by
  simpa only [rowMainLength_eq_rowMainLengthAt, longRowMainLength, shortRowMainLength] using
    sum_rowMainLengthCost (D.n j) D.k (D.columnCount τ 1) (D.weight τ)
      D.jetSize c ((D.halfGap : ℝ) ^ 2) D.jetSize_zero D.k_pos (D.k_le_n j)

/-- The cost per slack box in the row estimate, from the factorial and linear terms of the
jet size at lengths at most `2 * D.a`. -/
noncomputable def rowSizeBoxCost {P : Parameters} (D : Data P) : ℝ :=
  log ((2 * D.a : ℕ) + 1) + log (D.M / P.bigOmega D.towerExp)

/-- The standard maximum length is `2 * D.a`, with level-to-period ratio `M / Ω`. -/
lemma rowSizeBoxCost_eq_rowSizeBoxCostAt {P : Parameters} (D : Data P) :
    D.rowSizeBoxCost = rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp) :=
  rfl

/-- Putting the long row and one short row side by side in row zero costs at most
`D.rowSizeBoxCost` times the actual short row length at `τ`, in addition to their separate jet
sizes. To obtain the uniform cost in `rowSizeSlack`, bound this length by `natB + offWeight`. -/
lemma jetSize_rowMainLength_zero_le {P : Parameters} (D : Data P) (τ : D.Φ) :
    D.jetSize (D.rowMainLength τ 0) ≤
      D.jetSize (D.longRowMainLength τ) + D.jetSize (D.shortRowMainLength τ) +
        D.rowSizeBoxCost * D.shortRowMainLength τ := by
  have h_main : D.rowMainLength τ 0 = D.longRowMainLength τ + D.shortRowMainLength τ := by
    simp [rowMainLength, D.k_pos]
  have h_size : D.longRowMainLength τ + D.shortRowMainLength τ ≤ 2 * D.a := by
    have h := D.rowMainLength_add_halfGap_sq_le τ 0
    omega
  have h_short : 0 ≤ D.jetSize (D.shortRowMainLength τ) := by
    change 0 ≤ D.jetSize (D.weight τ)
    have h_log : 0 < D.logB := HasLogBound.pos D
    exact (by positivity : 0 ≤ 20 * (D.weight τ : ℝ) * D.logB).trans
      (D.jetSize_mem_Icc D.nat_le_of_hasLogBound).1
  rw [h_main]
  calc
    _ ≤ D.jetSize (D.longRowMainLength τ) + D.rowSizeBoxCost * D.shortRowMainLength τ := by
      refine (D.jetSize_le_add (r := D.longRowMainLength τ) (e := D.shortRowMainLength τ) le_rfl).trans ?_
      unfold rowSizeBoxCost
      gcongr
    _ ≤ _ := by linarith

/-- An upper bound for the total cost of slack boxes over the lifts and infinite places. -/
noncomputable def rowSizeSlack {P : Parameters} (D : Data P) : ℝ :=
  D.m * (D.f * (D.rowSizeBoxCost * (D.natB + D.offWeight + D.n D.m * D.halfGap ^ 2)))

/-- In the standard slack term, `natB + offWeight` bounds the short row at every place. -/
lemma rowSizeSlack_eq_rowSizeSlackAt {P : Parameters} (D : Data P) :
    D.rowSizeSlack =
      rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap D.rowSizeBoxCost := by
  simp only [rowSizeSlack, rowSizeSlackAt, Nat.cast_add]

/-- The sum of the sizes of the rows of the chain diagrams is at most the main row-size
contribution `D.chainSize` plus the cost of their slack boxes. -/
lemma sum_rowSizeSum_le {P : Parameters} (D : Data P) :
    ∑ j ∈ range D.m, D.rowSizeSum j ≤ D.chainSize + D.rowSizeSlack := by
  have h_box_nonneg : 0 ≤ D.rowSizeBoxCost :=
    add_nonneg (log_nonneg (le_add_of_nonneg_left (by positivity)))
      (log_nonneg D.le_of_hasLogBound)
  have h_row (j : ℕ) (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
      D.jetSize (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i)) ≤
        D.jetSize (D.rowMainLength τ i) + D.rowSizeBoxCost * D.halfGap ^ 2 := by
    grw [D.jetSize_le_add (D.diagramWeight_le_rowMainLength_add_halfGap_sq hj τ i),
      D.rowMainLength_add_halfGap_sq_le τ i, rowSizeBoxCost]
    simp only [Nat.cast_pow, le_refl]
  have h_firstRow (τ : D.Φ) : D.jetSize (D.columnCount τ 1 + D.weight τ) ≤
      D.jetSize (D.columnCount τ 1) + D.jetSize (D.weight τ) +
        D.rowSizeBoxCost * (D.natB + D.offWeight) := by
    have h := D.jetSize_rowMainLength_zero_le τ
    simp only [rowMainLength, ite_true, D.k_pos, longRowMainLength, shortRowMainLength] at h
    have h_weight : (D.weight τ : ℝ) ≤ (D.natB : ℝ) + D.offWeight := by
      exact_mod_cast D.weight_le_natB_add_offWeight τ
    exact h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h_weight h_box_nonneg))
  have h_first : ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) = #D.aPlaces * D.jetSize D.a := by
    simp [columnCount, apply_ite D.jetSize, D.jetSize_zero]
  let main : ℝ :=
    ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) + D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ)
  let slack : ℝ := D.f * (D.rowSizeBoxCost * (D.natB + D.offWeight + D.n D.m * D.halfGap ^ 2))
  have h_lift (j : ℕ) (hj : j ∈ range D.m) : D.rowSizeSum j ≤ main + slack := by
    calc D.rowSizeSum j
      _ ≤ ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
          (D.jetSize (D.rowMainLength τ i) + D.rowSizeBoxCost * D.halfGap ^ 2) := by
        grw [rowSizeSum, h_row j (mem_range.mp hj)]
      _ ≤ main + slack := by
        simp only [D.sum_range_jetSize_add_eq]
        calc
          _ ≤ ∑ τ : D.Φ, (D.jetSize (D.columnCount τ 1) + D.k * D.jetSize (D.weight τ) +
              D.rowSizeBoxCost * (D.natB + D.offWeight + D.n D.m * D.halfGap ^ 2)) := by
            refine sum_le_sum fun τ _ ↦ ?_
            have h_n : (D.n j : ℝ) ≤ D.n D.m := mod_cast D.n_mono (mem_range.mp hj).le
            have h_gap := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h_n (by positivity : (0 : ℝ) ≤ (D.halfGap : ℝ) ^ 2)) h_box_nonneg
            linarith [h_firstRow τ]
          _ = main + slack := by simp [main, slack, sum_add_distrib, mul_sum]
  calc ∑ j ∈ range D.m, D.rowSizeSum j
      ≤ D.m * (main + slack) := by grw [sum_le_sum h_lift, sum_const, card_range, nsmul_eq_mul]
    _ = D.chainSize + D.rowSizeSlack := by
      simp [main, slack, h_first, chainSize, rowSizeSlack, mul_add]

end New.Data

end
