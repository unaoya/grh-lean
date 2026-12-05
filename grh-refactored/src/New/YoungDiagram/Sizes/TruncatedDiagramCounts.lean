module

public import AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaJets
public import New.YoungDiagram.Weights.WeightColumns
public import Representations.SchurModule.YoungDiagram.General.ColumnCounts

/-!
# Counts in truncated diagrams

The counts separate columns of height one from the other columns below a fixed rank.
-/

open Finset

@[expose] public section

namespace DiscreteSeries

/-- The initial rank is one of the heights below a positive stage's rank. -/
lemma k_mem_range_columnStageRank_succ (k t j : ℕ) :
    k ∈ range (columnStageRank k t (j + 1)) := by
  simp [columnStageRank]

end DiscreteSeries

noncomputable section

namespace SchurModule

open DiscreteSeries Real Nat ThetaFunction

variable {Φ : Type} [DecidableEq Φ] (k t gap a : ℕ) (aPlaces : Finset Φ)
  (firstWeight : Φ → ℕ)

/-- Removing the height-one columns at `S` leaves `a` such columns at the places in
`aPlaces \ S` and zero at every other place. -/
lemma heightOneColumns_eraseHeightOne_at_rank {N : ℕ} (h_one : 1 < N)
    (S : Finset Φ) (v : Φ) :
    (heightOneColumns
      (eraseHeightOne (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) S) N v : ℝ) =
        if v ∈ aPlaces \ S then a else 0 := by
  rw [heightOneColumns_eraseHeightOne_eq_ite]
  by_cases hv : v ∈ S <;>
    simp [heightOneColumns, hv, h_one, columnCountsAt, columnCountAt_one, firstRowExcessAt]

/-- At the places in `S`, only the places in `aPlaces ∩ S` contribute height-one columns. -/
lemma sum_heightOneColumns_columnCountsAt {N : ℕ} (h_one : 1 < N) (S : Finset Φ) :
    (∑ v ∈ S,
      (heightOneColumns (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ)) =
        (a : ℝ) * #(aPlaces ∩ S) := by
  have h_columns (v : Φ) :
      (heightOneColumns (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ) =
        if v ∈ aPlaces then a else 0 := by
    simpa only [eraseHeightOne_empty, sdiff_empty] using
      heightOneColumns_eraseHeightOne_at_rank k t gap a aPlaces firstWeight h_one ∅ v
  have h_filter : S.filter (· ∈ aPlaces) = aPlaces ∩ S := by
    ext v
    simp [and_comm]
  simp_rw [h_columns, Nat.cast_ite, Nat.cast_zero]
  rw [← sum_filter, h_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The columns of height `k` alone contribute at least the initial rank times the weight. -/
lemma mul_weight_le_lowBoxesAt {halfGap w : ℕ} (hk : 1 < k) (h_gap : k + t + 1 ≤ halfGap)
    (j : ℕ) (v : Φ) (h_weight : firstWeight v = w + 3 * halfGap) :
    k * (w : ℝ) ≤ lowBoxCount (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a))
      (columnStageRank k t (j + 1)) v := by
  have h_rank : columnStageRank k t 1 ≤ halfGap := by
    simpa only [columnStageRank, one_mul, Nat.add_assoc] using h_gap
  have hw : k + t + 1 ≤ firstWeight v := by omega
  have h_columns : (w : ℤ) ≤
      columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a) v k := by
    rw [columnCountsAt, cast_columnCountAt_rank hk _ _ _ _ hw, h_weight]
    omega
  exact_mod_cast mul_le_lowBoxCount_of_column
    (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) v
    (mem_range.mp (k_mem_range_columnStageRank_succ k t j)) hk.ne' (by exact_mod_cast h_columns)

/-- The count of low columns is at most the weight plus the allowance for the other heights. -/
lemma lowColumnsAt_le (N : ℕ) (v : Φ) (w : ℕ) (x : ℝ)
    (h_weight : (firstWeight v : ℝ) ≤ w + x ^ 42)
    (h_budget : x ^ 42 + N * gap ≤ x ^ 60) :
    lowColumnCount (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v ≤
      (w : ℝ) + x ^ 60 := by
  calc (lowColumnCount (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ)
    _ ≤ firstWeight v + N * gap := by
      exact_mod_cast lowColumnCount_le_of_columnBound
        (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) v
        (N := N) (k := k) (w₁ := firstWeight v) (gap := gap)
        (fun i _ hi ↦ by
          simpa [columnCountsAt, hi] using
            columnCountAt_le k t gap (firstWeight v) (firstRowExcessAt aPlaces a v) i 0)
    _ ≤ w + x ^ 60 := by
      grw [h_weight, add_assoc, h_budget]

/-- The number of boxes in the low columns is at most the initial rank times the weight plus
the allowance for the other heights. -/
lemma lowBoxesAt_le (N : ℕ) (v : Φ) (w : ℕ) (x : ℝ)
    (h_weight : (firstWeight v : ℝ) ≤ w + x ^ 42)
    (h_budget : k * x ^ 42 + (N : ℝ) ^ 2 * gap ≤ x ^ 60) :
    lowBoxCount (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v ≤
      k * (w : ℝ) + x ^ 60 := by
  calc (lowBoxCount (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ)
    _ ≤ k * firstWeight v + (N * (N - 1) / 2 : ℕ) * gap := by
      exact_mod_cast lowBoxCount_le_of_columnBound
        (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) v
        (N := N) (k := k) (w₁ := firstWeight v) (gap := gap)
        (fun i _ hi ↦ by
          simpa [columnCountsAt, hi] using
            columnCountAt_le k t gap (firstWeight v) (firstRowExcessAt aPlaces a v) i 0)
    _ ≤ k * w + x ^ 60 := by
      grw [h_weight, Nat.div_le_self, sub_le, mul_add, add_assoc]
      exact add_le_add le_rfl (by simpa only [Nat.cast_mul, pow_two] using h_budget)

/-- Adding the boxes in the height-one columns to the boxes in the low columns
recovers the total box count. -/
lemma boxesAt_eq_aPlaces_add_low [Fintype Φ] {N : ℕ} (h_one : 1 < N) :
    (boxes (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N : ℝ) =
      #aPlaces * a + ∑ v : Φ,
        (lowBoxCount (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ) := by
  have h_height (v : Φ) :
      heightOneColumns (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v =
        if v ∈ aPlaces then a else 0 := by
    simp [heightOneColumns, h_one, columnCountsAt, columnCountAt_one, firstRowExcessAt]
  rw [boxes_eq_sum]
  simp_rw [h_height]
  simp [sum_add_distrib]

/-- A logarithmic budget for the total box bound also bounds the logarithm in any prime base. -/
lemma one_add_logb_boxesAt_le [Fintype Φ] {p N M : ℕ} [q : Fact p.Prime] (logB : ℝ)
    (h_one : 1 < N)
    (h_low : ∀ v : Φ,
      (lowBoxCount (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ) ≤ M)
    (h_budget : 1 + Real.log (Fintype.card Φ * (a : ℝ) + Fintype.card Φ * (M : ℝ) + 1) /
      (1 / 2) ≤ logB ^ 2) :
    1 + logb p
      (max (boxes (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N) 1 : ℕ) ≤
        logB ^ 2 := by
  have h_boxes : ((max (boxes (columnCountsAt k t gap firstWeight
      (firstRowExcessAt aPlaces a)) N) 1 : ℕ) : ℝ) ≤
        Fintype.card Φ * a + Fintype.card Φ * M + 1 := by
    grw [max_le_add_of_nonneg (Nat.zero_le _) zero_le_one, cast_add_one,
      boxesAt_eq_aPlaces_add_low k t gap a aPlaces firstWeight h_one, h_low, card_le_univ]
    simp
  have h_log : 1 / 2 ≤ Real.log p := by
    grw [← q.out.two_le]
    linarith [Real.log_two_gt_d9]
  calc
    _ ≤ 1 + Real.log (Fintype.card Φ * (a : ℝ) + Fintype.card Φ * (M : ℝ) + 1) /
        (1 / 2) := by
      grw [logb, ← h_log, h_boxes]
    _ ≤ logB ^ 2 := h_budget

end SchurModule

end

end
