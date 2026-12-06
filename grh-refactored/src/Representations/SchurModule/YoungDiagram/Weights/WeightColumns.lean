module

public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis
public import Representations.SchurModule.YoungDiagram.General.TowerWeights

/-!
# Columns of the definite weights

The column counts have support at height one and at the ranks in the lift tower.
The initial rank and the constant rank increment determine those heights.
-/

@[expose] public section


namespace DiscreteSeries

open Finset

lemma columnStageRank_succ (k t j : ℕ) :
    columnStageRank k t (j + 1) = columnStageRank k t j + (t + 1) := by
  simp only [columnStageRank, add_mul, one_mul, add_assoc]

lemma le_columnStageRank (k t j : ℕ) : k ≤ columnStageRank k t j := by
  simp [columnStageRank]

lemma columnStageRank_pos {k : ℕ} (hk : 0 < k) (t j : ℕ) :
    0 < columnStageRank k t j :=
  hk.trans_le (le_columnStageRank k t j)

/-- Each rank is even when the initial rank is even and the block length is odd. -/
lemma columnStageRank_even {k t : ℕ} (hk : Even k) (ht : Odd t) (j : ℕ) :
    Even (columnStageRank k t j) :=
  hk.add (ht.add_one.mul_left j)

/-- The lower bounds for the number of lifts and the initial rank imply that the initial rank
exceeds one. -/
lemma one_lt_rank_of_liftBounds {k m : ℕ} (hm : 10000 ≤ m) (hk : 100 * m ≤ k) : 1 < k := by
  omega

/-- A height strictly between successive ranks differs from the initial rank by a number
which is not divisible by the rank increment. -/
lemma not_dvd_sub_rank_of_mem_Ioo_columnStageRanks {k t j u : ℕ}
    (hu : u ∈ Ioo (columnStageRank k t j) (columnStageRank k t (j + 1))) :
    ¬ t + 1 ∣ u - k := by
  rw [mem_Ioo, columnStageRank, columnStageRank, mul_comm j, mul_comm (j + 1)] at hu
  exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := j) (by omega) (by omega)

end DiscreteSeries

namespace SchurModule

open DiscreteSeries Finset

/-- The positive column count at height `h` after cutting at `cut` is
`(entries (h - 1) - (entries h ⊔ cut) - 1).toNat`. -/
def positiveColumnCounts (entries : ℕ → ℤ) (cut : ℤ) (h : ℕ) : ℕ :=
  (entries (h - 1) - (entries h ⊔ cut) - 1).toNat

/-- The positive count is `(entries (h - 1) - max (entries h) cut - 1).toNat`. -/
lemma positiveColumnCounts_apply (entries : ℕ → ℤ) (cut : ℤ) (h : ℕ) :
    positiveColumnCounts entries cut h = (entries (h - 1) - (entries h ⊔ cut) - 1).toNat :=
  rfl

/-- The negative column count at height `h` for rank `rank` after cutting at `cut` is
`((entries (rank - h - 1) ⊓ cut) - entries (rank - h) - 1).toNat`. -/
def negativeColumnCounts (entries : ℕ → ℤ) (cut : ℤ) (rank h : ℕ) : ℕ :=
  ((entries (rank - h - 1) ⊓ cut) - entries (rank - h) - 1).toNat

/-- The negative count is `(min (entries (rank - h - 1)) cut - entries (rank - h) - 1).toNat`. -/
lemma negativeColumnCounts_apply (entries : ℕ → ℤ) (cut : ℤ) (rank h : ℕ) :
    negativeColumnCounts entries cut rank h =
      ((entries (rank - h - 1) ⊓ cut) - entries (rank - h) - 1).toNat :=
  rfl

/-- The definite column counts at each place use its first lift weight and long-row excess. -/
def columnCountsAt {Φ : Type*} (k t gap : ℕ)
    (firstWeight firstRowExcess : Φ → ℕ) (τ : Φ) (h : ℕ) : ℕ :=
  columnCountAt k t gap (firstWeight τ) (firstRowExcess τ) h

/-- The column counts on the branched weights use the same kept heights at every place. -/
def branchingColumnCountsAt {Φ : Type*}
    (columns : Φ → ℕ → ℕ) (kept : ℕ → ℕ) (τ : Φ) (h : ℕ) : ℕ :=
  branchingColumnsAt (columns τ) kept h

lemma halfGap_le_liftWeightAt (κ halfGap j : ℕ) : halfGap ≤ liftWeightAt κ halfGap j := by
  simp only [liftWeightAt, shiftedWeightAt, add_mul, one_mul]
  omega

lemma columnCountAt_one (k t gap firstWeight a : ℕ) : columnCountAt k t gap firstWeight a 1 = a := by
  simp [columnCountAt]

/-- There are `firstWeight - columnStageRank k t 1 / 2` columns of height `k`. -/
lemma cast_columnCountAt_rank {k : ℕ} (hk : 1 < k) (t gap firstWeight a : ℕ)
    (hw : k + t + 1 ≤ firstWeight) :
    (columnCountAt k t gap firstWeight a k : ℤ) = firstWeight - columnStageRank k t 1 / 2 := by
  rw [columnCountAt, ite_eq_right hk.ne', ite_eq_left rfl]
  simp only [columnStageRank, one_mul]
  omega

/-- At the rank of lift `j + 1`, the column count is the gap minus the rank increment. -/
lemma cast_columnCountAt_stage_succ {k : ℕ} (hk : 1 < k)
    (t halfGap firstWeight a j : ℕ) (hg : k + t + 1 ≤ halfGap) :
    (columnCountAt k t (2 * halfGap) firstWeight a (columnStageRank k t (j + 1)) : ℤ) =
      2 * halfGap - (t + 1) := by
  have h_lt : k < columnStageRank k t (j + 1) := by
    rw [columnStageRank_succ]
    exact (le_columnStageRank k t j).trans_lt (Nat.lt_add_of_pos_right (by omega))
  have h_dvd : t + 1 ∣ columnStageRank k t (j + 1) - k := by simp [columnStageRank]
  rw [columnCountAt, ite_eq_right (hk.trans h_lt).ne', ite_eq_right h_lt.ne',
    ite_eq_left ⟨h_lt, h_dvd⟩]
  omega

/-- No column has a height below `k` other than one. -/
lemma columnCountAt_eq_zero_of_lt_rank (k t gap firstWeight a : ℕ)
    {u : ℕ} (h_one : u ≠ 1) (hu : u < k) : columnCountAt k t gap firstWeight a u = 0 := by
  simp [columnCountAt, h_one, hu.ne, hu.not_gt]

/-- No column has a height strictly between successive ranks. -/
lemma columnCountAt_eq_zero_of_mem_Ioo_columnStageRanks {k : ℕ} (hk : 1 < k)
    (t gap firstWeight a j : ℕ) {u : ℕ}
    (hu : u ∈ Ioo (columnStageRank k t j) (columnStageRank k t (j + 1))) :
    columnCountAt k t gap firstWeight a u = 0 := by
  have h_lt : k < u := (le_columnStageRank k t j).trans_lt (mem_Ioo.1 hu).1
  simp [columnCountAt, (hk.trans h_lt).ne', h_lt.ne', not_dvd_sub_rank_of_mem_Ioo_columnStageRanks hu]

/-- Below the initial rank, only the columns of height one contribute to the sum. -/
lemma cast_sum_columnCountAt_Ioo_rank {k : ℕ} (hk : 1 < k) (t gap firstWeight a p : ℕ) :
    ((∑ u ∈ Ioo p k, columnCountAt k t gap firstWeight a u : ℕ) : ℤ) =
      if p = 0 then (a : ℤ) else 0 := by
  rw [sum_eq_ite 1 fun u hu h_one ↦
    columnCountAt_eq_zero_of_lt_rank k t gap firstWeight a h_one (mem_Ioo.1 hu).2]
  simp [columnCountAt_one, hk]

/-- At the next rank the sum adds just the columns of the preceding rank's height. -/
lemma sum_columnCountAt_Ioo_columnStageRank_succ {k : ℕ} (hk : 1 < k)
    (t gap firstWeight a j : ℕ) {p : ℕ} (hp : p < columnStageRank k t j) :
    ∑ u ∈ Ioo p (columnStageRank k t (j + 1)), columnCountAt k t gap firstWeight a u =
      ∑ u ∈ Ioo p (columnStageRank k t j), columnCountAt k t gap firstWeight a u +
        columnCountAt k t gap firstWeight a (columnStageRank k t j) := by
  have h_subset : Ioc p (columnStageRank k t j) ⊆ Ioo p (columnStageRank k t (j + 1)) :=
    Ioc_subset_Ioo_right (by simp [columnStageRank_succ])
  have h_zero : ∀ u ∈ Ioo p (columnStageRank k t (j + 1)), u ∉ Ioc p (columnStageRank k t j) →
      columnCountAt k t gap firstWeight a u = 0 := fun u hu hu_not_mem ↦
    columnCountAt_eq_zero_of_mem_Ioo_columnStageRanks hk t gap firstWeight a j (by grind)
  rw [sum_Ioo_add_eq_sum_Ioc hp, sum_subset h_subset h_zero]

end SchurModule

end
