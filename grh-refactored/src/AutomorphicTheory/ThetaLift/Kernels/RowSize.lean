module

public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.ThetaLift.Kernels.RowCosts
public import Foundations.LinearAlgebra.General.LinearAlgebra.MatrixWeightsAndSubstitutions
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-! # Sizes of the rows of the lift diagrams -/

open DiscreteSeries Finset MatrixAlgebra SchurModule ThetaLift

@[expose] public section



namespace SchurModule

/-- The length of a row in a lift diagram exceeds its main length by at most
`halfGap ^ 2` boxes. The only contributing heights are one and the ranks in the tower. -/
lemma diagramWeight_le_rowMainLength_add_halfGap_sq {Φ : Type} [Fintype Φ]
    (k t m halfGap : ℕ) (short long : Φ → ℕ)
    (hk : 1 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_slack : m * (2 * halfGap) + halfGap ≤ halfGap ^ 2)
    {j : ℕ} (hj : j < m) (τ : Φ) (i : ℕ) :
    diagramWeight (fun _ ↦ columnStageRank k t (j + 1))
      (columnCountsAt k t (2 * halfGap) (fun v ↦ liftWeightAt (short v) halfGap 1) long)
      (τ, i) ≤ rowMainLengthAt k (long τ) (short τ) i + halfGap ^ 2 := by
  rw [diagramWeight_apply]
  let first := liftWeightAt (short τ) halfGap 1
  let count := columnCountAt k t (2 * halfGap) first (long τ)
  let main := rowMainLengthAt k (long τ) (short τ) i
  have h_empty (l : ℕ) (hi : columnStageRank k t l ≤ i) :
      ∑ u ∈ Ioo i (columnStageRank k t (l + 1)), count u = 0 :=
    sum_eq_zero fun u hu ↦ columnCountAt_eq_zero_of_mem_Ioo_columnStageRanks hk _ _ _ _ l
      (Ioo_subset_Ioo_left hi hu)
  have h_rows (l : ℕ) :
      ∑ u ∈ Ioo i (columnStageRank k t (l + 1)), count u ≤
        main + (l + 1) * (2 * halfGap) + halfGap := by
    induction l with
    | zero =>
      by_cases hi : i < k
      · have h_index : i < columnStageRank k t 0 := by simpa [columnStageRank] using hi
        rw [sum_columnCountAt_Ioo_columnStageRank_succ hk _ _ _ _ 0 h_index]
        have h_rank : columnStageRank k t 0 = k := by simp [columnStageRank]
        rw [h_rank]
        have h_head := cast_sum_columnCountAt_Ioo_rank hk t (2 * halfGap) first (long τ) i
        have h_count : count k ≤ first := by
          simp [count, columnCountAt, hk.ne']
        have h_weight : first = short τ + 2 * halfGap + halfGap := by
          simp [first, liftWeightAt, shiftedWeightAt]
          omega
        simp only [count] at h_count ⊢
        simp only [main, rowMainLengthAt, hi, ite_true, Nat.zero_add, Nat.one_mul]
        split_ifs with h_zero
        · rw [ite_eq_left h_zero] at h_head
          omega
        · rw [ite_eq_right h_zero] at h_head
          omega
      · rw [h_empty 0 (by simpa [columnStageRank] using Nat.le_of_not_gt hi)]
        exact Nat.zero_le _
    | succ l ih =>
      by_cases hi : i < columnStageRank k t (l + 1)
      · rw [sum_columnCountAt_Ioo_columnStageRank_succ hk _ _ _ _ (l + 1) hi]
        have h_count := cast_columnCountAt_stage_succ hk t halfGap first (long τ) l h_gap
        simp only [count, Nat.add_mul, Nat.one_mul] at ih ⊢
        omega
      · rw [h_empty (l + 1) (Nat.le_of_not_gt hi)]
        exact Nat.zero_le _
  have h_stage := Nat.mul_le_mul_right (2 * halfGap) (Nat.succ_le_of_lt hj)
  rw [Nat.succ_eq_add_one] at h_stage
  exact (h_rows j).trans (by omega)

end SchurModule

namespace ThetaLift

/-- The allowance of `halfGap ^ 2` boxes fits within twice the maximum long row length. -/
lemma rowMainLength_add_halfGap_sq_le (k a halfGap shortBound long short i : ℕ)
    (h_long : long ≤ a) (h_short : short ≤ shortBound)
    (h_slack : shortBound + halfGap ^ 2 ≤ a) :
    rowMainLengthAt k long short i + halfGap ^ 2 ≤ 2 * a := by
  unfold rowMainLengthAt
  split_ifs <;> omega

/-- The total jet cost is bounded by the main lengths over all stages plus the cost
of their slack boxes. -/
lemma sum_tower_rowSizeSumAt_le {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (places : Finset Φ) (a k t m halfGap shortBound : ℕ) (short : Φ → ℕ) (q : ℝ)
    (hq : 1 ≤ q) (hk : 1 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_rowSlack : m * (2 * halfGap) + halfGap ≤ halfGap ^ 2)
    (h_short : ∀ τ, short τ ≤ shortBound) (h_total : shortBound + halfGap ^ 2 ≤ a) :
    (∑ j ∈ range m, rowSizeSumAt (columnStageRank k t j) (columnStageRank k t (j + 1))
      (columnCountsAt k t (2 * halfGap) (fun v ↦ liftWeightAt (short v) halfGap 1)
        (firstRowExcessAt places a)) (jetRowSize q)) ≤
        m * (#places * jetRowSize q a + k * ∑ τ, jetRowSize q (short τ)) +
          rowSizeSlackAt m (Fintype.card Φ) shortBound (columnStageRank k t m) halfGap
            (rowSizeBoxCostAt (2 * a) q) := by
  let long := firstRowExcessAt places a
  let row (j : ℕ) (τ : Φ) (i : ℕ) := diagramWeight (fun _ ↦ columnStageRank k t (j + 1))
    (columnCountsAt k t (2 * halfGap) (fun v ↦ liftWeightAt (short v) halfGap 1) long) (τ, i)
  let excess (j : ℕ) (τ : Φ) (i : ℕ) := row j τ i - rowMainLengthAt k (long τ) (short τ) i
  have h_long (τ : Φ) : long τ ≤ a := by
    unfold long firstRowExcessAt
    split_ifs <;> omega
  have h_excess (j : ℕ) (hj : j < m) (τ : Φ) (i : ℕ) :
      excess j τ i ≤ halfGap ^ 2 := by
    have h_row := diagramWeight_le_rowMainLength_add_halfGap_sq k t m halfGap short long
      hk h_gap h_rowSlack hj τ i
    exact Nat.sub_le_of_le_add (by simpa only [row, add_comm] using h_row)
  have h_cost := sum_stage_jetRowSize_le_of_excess_bounds hq
    (m := m) (rankBound := columnStageRank k t m) (lengthBound := 2 * a)
    (shortBound := shortBound) (excessBound := halfGap ^ 2)
    (Nat.zero_lt_of_lt hk) (columnStageRank k t) long short row excess
    (fun j _ ↦ le_columnStageRank k t j) (fun _ _ ↦ by unfold columnStageRank; gcongr) h_short
    (fun j _ τ i _ ↦
      show row j τ i ≤ rowMainLengthAt k (long τ) (short τ) i + excess j τ i from by
        dsimp only [excess]
        omega)
    (fun j hj τ i _ ↦ (Nat.add_le_add_left (h_excess j hj τ i) _).trans
      (rowMainLength_add_halfGap_sq_le k a halfGap shortBound (long τ) (short τ) i
        (h_long τ) (h_short τ) h_total))
    (fun j hj τ i _ ↦ h_excess j hj τ i)
  have h_sum : ∑ τ, jetRowSize q (long τ) = #places * jetRowSize q a := by
    have h_zero : jetRowSize q 0 = 0 := by simp [jetRowSize]
    simp only [long, firstRowExcessAt, apply_ite (jetRowSize q), h_zero]
    simp
  rw [h_sum] at h_cost
  calc
    _ ≤ _ := h_cost
    _ = _ := by rw [rowSizeSlackAt, rowSizeBoxCostAt, Nat.cast_pow]; ring

end ThetaLift
