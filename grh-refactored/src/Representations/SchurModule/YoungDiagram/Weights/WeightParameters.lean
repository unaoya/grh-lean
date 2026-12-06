module

public import Representations.SchurModule.YoungDiagram.Indices.TargetParameter
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import Representations.SchurModule.YoungDiagram.General.Blocks

/-! # Lift-diagram weights and column counts -/

open MatrixAlgebra DiscreteSeries Finset

@[expose] public section


noncomputable section

namespace SchurModule

/-- The number of columns that keep a height `u < k` under branching is `0`. -/
lemma keptColumnsAt_eq_zero_of_lt {k u : ℕ} (t halfGap : ℕ) (hu : u < k) :
    keptColumnsAt k t halfGap u = 0 :=
  ite_eq_right (fun h ↦ hu.not_ge h.1)

/-- At each height, at most one half-gap of columns keep their height. -/
lemma keptColumnsAt_le_halfGap (k t halfGap u : ℕ) : keptColumnsAt k t halfGap u ≤ halfGap := by
  unfold keptColumnsAt
  split_ifs <;> omega

/-- Above the initial rank, at most one half-gap of columns lose a box. -/
lemma columnCountAt_sub_keptColumnsAt_le_halfGap (t halfGap firstWeight long : ℕ)
    {k u : ℕ} (hk : 1 < k) (hu : k < u) :
    columnCountAt k t (2 * halfGap) firstWeight long u - keptColumnsAt k t halfGap u ≤ halfGap := by
  have h_one : u ≠ 1 := by omega
  simp only [columnCountAt, keptColumnsAt, h_one, hu.ne', hu, hu.le, true_and, ite_false]
  split_ifs <;> omega

/-- At a height at least the initial rank, the kept columns and the shortened
columns from the next height each contribute at most one half gap. -/
lemma branchingColumnsAt_columnCountAt_le_two_mul_halfGap
    {k u : ℕ} (hk : 1 < k) (hu : k ≤ u) (t halfGap firstWeight long : ℕ) :
    branchingColumnsAt (columnCountAt k t (2 * halfGap) firstWeight long)
      (keptColumnsAt k t halfGap) u ≤ 2 * halfGap := by
  simpa only [branchingColumnsAt, two_mul, Nat.succ_eq_add_one] using
    add_le_add (keptColumnsAt_le_halfGap k t halfGap u)
      (columnCountAt_sub_keptColumnsAt_le_halfGap t halfGap firstWeight long hk
        (Nat.lt_succ_of_le hu))

/-- At any height, the columns that keep their height are among the original
columns at that height. -/
lemma keptColumnsAt_le_columnCountAt
    {k t halfGap firstWeight : ℕ} (hk : 1 < k)
    (h_gap : k + t + 1 ≤ halfGap) (h_weight : 2 * halfGap ≤ firstWeight) (long u : ℕ) :
    keptColumnsAt k t halfGap u ≤ columnCountAt k t (2 * halfGap) firstWeight long u := by
  grind [keptColumnsAt, columnCountAt]

end SchurModule

namespace SchurModule

open DiscreteSeries Finset

/-- The next highest weight is obtained from the lift diagram by a constant shift.
The part of the new highest weight outside the old rank has that constant value. -/
lemma highestWeightEntry_columnStageRank_succ
    {k t : ℕ} (h_t : Odd t) (long : ℕ) (κ : ℕ → ℕ) (j : ℕ) {p : ℕ}
    (hp : p < columnStageRank k t (j + 1)) :
    let rank := columnStageRank k t
    let weight j p := highestWeightEntry (rank j) p (doubledColumnParameterAt k t long κ p)
    weight (j + 1) p = liftDiagramAt (rank j) (rank (j + 1)) (κ (j + 1)) (weight j) p +
      (rank j / 2 - κ (j + 1)) := by
  dsimp only
  obtain ⟨s, hs⟩ := h_t
  have h_rank := columnStageRank_succ k t j
  rcases lt_or_ge p (columnStageRank k t j) with h_old | h_new
  · have h_shift : twiceBlockEntry (columnStageRank k t (j + 1)) p =
        twiceBlockEntry (columnStageRank k t j) p + (t + 1) := by
      grind [twiceBlockEntry]
    rw [liftDiagramAt, ite_eq_left h_old, highestWeightEntry, highestWeightEntry, h_shift]
    omega
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h_new
    have h_shift :
        twiceBlockEntry (columnStageRank k t (j + 1)) (columnStageRank k t j + b) =
          twiceBlockEntry (t + 1) b - columnStageRank k t j := by
      grind [twiceBlockEntry]
    have h_block : doubledColumnParameterAt k t long κ (columnStageRank k t j + b) =
        twiceBlockEntry (t + 1) b - 2 * κ (j + 1) :=
      doubledColumnParameterAt_block k t long κ j (by omega)
    rw [liftDiagramAt, ite_eq_right (Nat.le_add_right _ _).not_gt, highestWeightEntry, h_shift, h_block]
    omega

/-- In the first lift diagram only the first row has extra boxes. -/
lemma liftDiagramAt_columnStageRank_zero {k t : ℕ} (long : ℕ) (κ : ℕ → ℕ)
    {p : ℕ} (hp : p < k) :
    liftDiagramAt (columnStageRank k t 0) (columnStageRank k t 1) (κ 1)
        (fun q ↦ highestWeightEntry (columnStageRank k t 0) q
          (doubledColumnParameterAt k t long κ q)) p =
      (if p = 0 then (long : ℤ) else 0) + (κ 1 - columnStageRank k t 1 / 2) := by
  grind [liftDiagramAt, highestWeightEntry, columnStageRank, doubledColumnParameterAt]

/-- At each step after the first, every row within the current rank gains the gap
less the rank increment. -/
lemma liftDiagramAt_columnStageRank_succ
    {k t : ℕ} (h_t : Odd t) (long base halfGap j : ℕ) {p : ℕ}
    (hp : p < columnStageRank k t (j + 1)) :
    let rank := columnStageRank k t
    let κ := liftWeightAt base halfGap
    let weight j p := highestWeightEntry (rank j) p (doubledColumnParameterAt k t long κ p)
    liftDiagramAt (rank (j + 1)) (rank (j + 2)) (κ (j + 2)) (weight (j + 1)) p =
      liftDiagramAt (rank j) (rank (j + 1)) (κ (j + 1)) (weight j) p +
        (2 * halfGap - (t + 1)) := by
  dsimp only
  have h_next := highestWeightEntry_columnStageRank_succ h_t long (liftWeightAt base halfGap) j hp
  dsimp only at h_next
  rw [liftDiagramAt, ite_eq_left hp, h_next]
  have h_ranks : columnStageRank k t (j + 2) = columnStageRank k t j + 2 * (t + 1) := by
    rw [columnStageRank_succ, columnStageRank_succ]
    omega
  have h_weight : liftWeightAt base halfGap (j + 2) = liftWeightAt base halfGap (j + 1) + 2 * halfGap := by
    simp only [liftWeightAt, shiftedWeightAt]
    ring
  rw [h_ranks, h_weight]
  push_cast
  omega

/-- Each row of a lift diagram counts the columns above that row and strictly
below the next rank. -/
lemma liftDiagramAt_eq_sum_columnCountAt
    {k t halfGap : ℕ} (hk : 1 < k) (h_t : Odd t) (h_gap : k + t + 1 ≤ halfGap)
    (long base j p : ℕ) :
    let rank := columnStageRank k t
    let κ := liftWeightAt base halfGap
    let weight j p := highestWeightEntry (rank j) p (doubledColumnParameterAt k t long κ p)
    liftDiagramAt (rank j) (rank (j + 1)) (κ (j + 1)) (weight j) p =
      (∑ u ∈ Ioo p (rank (j + 1)), columnCountAt k t (2 * halfGap) (κ 1) long u : ℕ) := by
  dsimp only
  have h_short (i : ℕ) (hp : columnStageRank k t i ≤ p) :
      ∑ u ∈ Ioo p (columnStageRank k t (i + 1)),
        columnCountAt k t (2 * halfGap) (liftWeightAt base halfGap 1) long u = 0 := by
    exact sum_eq_zero fun u hu ↦ columnCountAt_eq_zero_of_mem_Ioo_columnStageRanks hk t _ _ _ i
      (Ioo_subset_Ioo_left hp hu)
  induction j with
  | zero =>
    rcases le_or_gt k p with hp | hp
    · have h_rank : columnStageRank k t 0 ≤ p := by simpa [columnStageRank] using hp
      rw [liftDiagramAt, ite_eq_right h_rank.not_gt, h_short 0 h_rank, Nat.cast_zero]
    · have h_weight := h_gap.trans (halfGap_le_liftWeightAt base halfGap 1)
      have hp' : p < columnStageRank k t 0 := by simpa [columnStageRank] using hp
      rw [liftDiagramAt_columnStageRank_zero long _ hp,
        sum_columnCountAt_Ioo_columnStageRank_succ hk t _ _ _ 0 hp',
        Nat.cast_add]
      simp only [columnStageRank, zero_mul, add_zero, one_mul]
      rw [cast_sum_columnCountAt_Ioo_rank hk _ _ _ _ _,
        cast_columnCountAt_rank hk _ _ _ _ h_weight]
      simp [columnStageRank]
  | succ j ih =>
    rcases le_or_gt (columnStageRank k t (j + 1)) p with hp | hp
    · rw [liftDiagramAt, ite_eq_right hp.not_gt, h_short (j + 1) hp, Nat.cast_zero]
    · rw [liftDiagramAt_columnStageRank_succ h_t long base halfGap j hp, ih,
        sum_columnCountAt_Ioo_columnStageRank_succ hk t _ _ _ (j + 1) hp,
        Nat.cast_add, cast_columnCountAt_stage_succ hk _ _ _ _ _ h_gap]

/-- The original rows have at most the next lift weight, plus the extra length
in the first row. Rows introduced later gain at most one gap at each step. -/
lemma liftDiagramAt_columnStageRank_le
    {k t m j : ℕ} (hk : 0 < k) (h_t : Odd t) (hj : j < m) (long base halfGap p : ℕ) :
    let rank := columnStageRank k t
    let κ := liftWeightAt base halfGap
    let weight j p := highestWeightEntry (rank j) p (doubledColumnParameterAt k t long κ p)
    liftDiagramAt (rank j) (rank (j + 1)) (κ (j + 1)) (weight j) p ≤
      if p = 0 then (long + κ (j + 1) : ℤ)
      else if p < k then (κ (j + 1) : ℤ) else m * (2 * halfGap) := by
  dsimp only
  let rank := columnStageRank k t
  let κ := liftWeightAt base halfGap
  let weight j p := highestWeightEntry (rank j) p (doubledColumnParameterAt k t long κ p)
  have h_count (i : ℕ) : liftDiagramAt (rank i) (rank (i + 1)) (κ (i + 1)) (weight i) p ≤
      (if p = 0 then (long : ℤ) else 0) + (if p < k then (κ 1 : ℤ) else 0) + i * (2 * halfGap) := by
    induction i with
    | zero =>
      rcases lt_or_ge p k with hp | hp
      · rw [liftDiagramAt_columnStageRank_zero long κ hp, ite_eq_left hp]
        omega
      · have h_rank : rank 0 ≤ p := by simpa [rank, columnStageRank] using hp
        rw [liftDiagramAt, ite_eq_right h_rank.not_gt]
        positivity
    | succ i ih =>
      rcases lt_or_ge p (rank (i + 1)) with hp | hp
      · have h_step := liftDiagramAt_columnStageRank_succ h_t long base halfGap i hp
        dsimp only at h_step
        dsimp only [rank, κ, weight] at ih ⊢
        rw [h_step]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℤ) t]
      · rw [liftDiagramAt, ite_eq_right hp.not_gt]
        positivity
  have h_weight : κ (j + 1) = κ 1 + j * (2 * halfGap) := by
    simp only [κ, liftWeightAt, shiftedWeightAt]
    ring
  have h_gap : (j * (2 * halfGap) : ℤ) ≤ m * (2 * halfGap) := by gcongr
  grind [h_count j]

/-- The highest weight at a given stage is its last entry plus the number of
columns above the given row. -/
lemma highestWeightEntry_eq_lastWeightEntryAt_add_sum_columnCountAt
    {k t halfGap : ℕ} (hk : 1 < k) (h_t : Odd t) (h_gap : k + t + 1 ≤ halfGap)
    (long base j : ℕ) {p : ℕ} (hp : p < columnStageRank k t j) :
    let rank := columnStageRank k t
    let κ := liftWeightAt base halfGap
    highestWeightEntry (rank j) p (doubledColumnParameterAt k t long κ p) =
      lastWeightEntryAt j (rank (j - 1)) (κ j) +
        (∑ u ∈ Ioo p (rank j), columnCountAt k t (2 * halfGap) (κ 1) long u : ℕ) := by
  dsimp only
  cases j with
  | zero =>
    have hp' : p < k := by simpa [columnStageRank] using hp
    simp only [columnStageRank, zero_mul, add_zero]
    rw [cast_sum_columnCountAt_Ioo_rank hk _ _ _ _ _]
    simp only [highestWeightEntry, doubledColumnParameterAt, ite_eq_left hp',
      lastWeightEntryAt]
    split_ifs <;> omega
  | succ j =>
    have h_next := highestWeightEntry_columnStageRank_succ h_t long (liftWeightAt base halfGap) j hp
    have h_count := liftDiagramAt_eq_sum_columnCountAt hk h_t h_gap long base j p
    dsimp only at h_next h_count
    rw [h_next, h_count, add_comm, lastWeightEntryAt, ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel]

/-- The first target entries form the doubled centred block of length `k - 1`. -/
lemma two_mul_targetParameterAt_of_lt
    {k p : ℕ} (hk : Even k) (weight halfGap : ℕ) (hp : p + 1 < k) :
    2 * targetParameterAt k weight halfGap p = twiceBlockEntry (k - 1) p := by
  obtain ⟨v, hv⟩ := hk
  rw [targetParameterAt, ite_eq_left hp, twiceBlockEntry]
  omega

/-- At the position preceding each column rank, the row parameter inserts the
corresponding target entry. -/
lemma doubledRowParameterAt_columnStageRank_sub_one
    {k : ℕ} (hk : 0 < k) (t : ℕ) (target : ℕ → ℤ) (κ : ℕ → ℕ) (j : ℕ) :
    doubledRowParameterAt k t target κ (columnStageRank k t j - 1) =
      2 * target (k - 1 + j) := by
  have h_rank : k ≤ columnStageRank k t j := le_columnStageRank k t j
  have h_index : columnStageRank k t j - 1 + 1 - k = (t + 1) * j := by
    rw [columnStageRank, mul_comm]
    omega
  have h_not_lt : ¬columnStageRank k t j - 1 + 1 < k := by omega
  rw [doubledRowParameterAt, ite_eq_right h_not_lt, h_index, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ t.succ_pos]

/-- Between the inserted entries, the ordered row parameter is a block of
length `t` with centre given by the lift weight. -/
lemma doubledRowParameterAt_columnStageRank_add
    (k t : ℕ) (target : ℕ → ℤ) (κ : ℕ → ℕ) (j : ℕ) {b : ℕ} (hb : b < t) :
    doubledRowParameterAt k t target κ (columnStageRank k t j + b) =
      twiceBlockEntry t b - 2 * κ (j + 1) := by
  have h_rank := le_columnStageRank k t j
  have h_index : columnStageRank k t j + b + 1 - k = b + 1 + (t + 1) * j := by
    rw [columnStageRank, mul_comm]
    omega
  have h_not_lt : ¬columnStageRank k t j + b + 1 < k := by omega
  have h_lt : b + 1 < t + 1 := Nat.succ_lt_succ hb
  have h_mod : (b + 1 + (t + 1) * j) % (t + 1) = b + 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_lt]
  have h_div : (b + 1 + (t + 1) * j) / (t + 1) = j := by
    rw [Nat.add_mul_div_left _ _ t.succ_pos, Nat.div_eq_of_lt h_lt, zero_add]
  simp [doubledRowParameterAt, h_not_lt, h_index, Nat.dvd_iff_mod_eq_zero, h_mod, h_div]

/-- The doubled row and column parameters differ by one plus twice the number
of columns retained at height `p + 1`. -/
lemma doubledRowParameterAt_sub_doubledColumnParameterAt
    {k t halfGap : ℕ} (hk : 0 < k) (h_even : Even k) (h_odd : Odd t)
    (h_gap : k + t + 1 ≤ halfGap) (weight long p : ℕ) :
    let κ := liftWeightAt weight halfGap
    doubledRowParameterAt k t (targetParameterAt k weight halfGap) κ p -
      doubledColumnParameterAt k t long κ (p + 1) - 1 =
        2 * (keptColumnsAt k t halfGap (p + 1)) := by
  dsimp only
  obtain ⟨s, hs⟩ := h_odd
  rw [doubledRowParameterAt, doubledColumnParameterAt, keptColumnsAt]
  by_cases h_head : p + 1 < k
  · simp only [ite_eq_left h_head, two_mul_targetParameterAt_of_lt h_even _ _ h_head,
      h_head.not_ge, false_and, twiceBlockEntry, p.succ_ne_zero, ite_false]
    omega
  by_cases h_dvd : t + 1 ∣ p + 1 - k
  · have h_kept : k ≤ p + 1 ∧ t + 1 ∣ p + 1 - k := ⟨not_lt.1 h_head, h_dvd⟩
    simp only [ite_eq_right h_head, ite_eq_left h_dvd, ite_eq_left h_kept,
      targetParameterAt_sub_one_add _ _ _ _ hk, Nat.mod_eq_zero_of_dvd h_dvd, twiceBlockEntry]
    omega
  · have h_mod : (p + 1 - k) % (t + 1) ≠ 0 := mt Nat.dvd_of_mod_eq_zero h_dvd
    simp only [ite_eq_right h_head, h_dvd, and_false, ite_false, twiceBlockEntry]
    omega

/-- No column of the penultimate height keeps its height, since that height
lies strictly between the last two column ranks. -/
lemma keptColumnsAt_columnStageRank_sub_one
    {k t m : ℕ} (h_odd : Odd t) (hm : 0 < m) (halfGap : ℕ) :
    keptColumnsAt k t halfGap (columnStageRank k t m - 1) = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨s, hs⟩ := h_odd
  have h_rank := columnStageRank_succ k t l
  have h_between : columnStageRank k t (l + 1) - 1 ∈
      Ioo (columnStageRank k t l) (columnStageRank k t (l + 1)) := by
    rw [mem_Ioo]
    omega
  exact ite_eq_right fun h_block ↦ not_dvd_sub_rank_of_mem_Ioo_columnStageRanks h_between h_block.2

/-- The sum of columns after branching telescopes in the numbers of retained
columns, leaving one correction at each endpoint. -/
lemma sum_branchingColumnsAt_add_kept
    (columns kept : ℕ → ℕ) {u N : ℕ} (hN : u ≤ N)
    (h_kept : ∀ i, kept i ≤ columns i) :
    ∑ v ∈ Ico u N, branchingColumnsAt columns kept v + kept N =
      ∑ v ∈ Ico (u + 1) (N + 1), columns v + kept u := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN, sum_Ico_succ_top (Nat.add_le_add_right hN 1), branchingColumnsAt]
    grind [h_kept (N + 1)]

/-- The retained columns correct the branching sum at its two endpoints. -/
lemma sum_branchingColumnsAt_columnCountAt_add_keptColumnsAt
    {k t halfGap firstWeight : ℕ} (hk : 1 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_weight : 2 * halfGap ≤ firstWeight) (long : ℕ) {u N : ℕ} (hN : u ≤ N) :
    let columns := columnCountAt k t (2 * halfGap) firstWeight long
    let kept := keptColumnsAt k t halfGap
    ∑ v ∈ Ico u N, branchingColumnsAt columns kept v + kept N =
      ∑ v ∈ Ico (u + 1) (N + 1), columns v + kept u :=
  sum_branchingColumnsAt_add_kept _ _ hN (keptColumnsAt_le_columnCountAt hk h_gap h_weight long)

/-- The last entry at a column rank is the constant shift for the next lift
plus the number of columns of full height. -/
lemma lastWeightEntryAt_eq_columnCountAt
    {k t halfGap : ℕ} (hk : 1 < k) (h_t : Odd t) (h_gap : k + t + 1 ≤ halfGap)
    (long base j : ℕ) :
    let rank := columnStageRank k t
    let κ := liftWeightAt base halfGap
    lastWeightEntryAt j (rank (j - 1)) (κ j) =
      rank (j + 1) / 2 - κ (j + 1) + columnCountAt k t (2 * halfGap) (κ 1) long (rank j) := by
  dsimp only
  let p := columnStageRank k t j - 1
  have hp : p < columnStageRank k t j :=
    Nat.sub_one_lt (columnStageRank_pos (by omega : 0 < k) t j).ne'
  have h_empty : Ioo p (columnStageRank k t j) = ∅ := by
    ext w
    simp [p]
    omega
  have h_diagram := liftDiagramAt_eq_sum_columnCountAt hk h_t h_gap long base j p
  dsimp only at h_diagram
  rw [sum_columnCountAt_Ioo_columnStageRank_succ hk t _ _ _ j hp, h_empty, sum_empty,
    zero_add, liftDiagramAt, ite_eq_left hp] at h_diagram
  have h_entry := highestWeightEntry_eq_lastWeightEntryAt_add_sum_columnCountAt
    hk h_t h_gap long base j hp
  dsimp only at h_entry
  rw [h_empty, sum_empty, Nat.cast_zero, add_zero] at h_entry
  rw [h_entry] at h_diagram
  omega

/-- For even initial rank and odd step width, subtracting the doubled block
from the doubled column parameter gives an even integer. -/
lemma two_mul_highestWeightEntry_doubledColumnParameterAt
    {k t : ℕ} (hk : Even k) (ht : Odd t) (long : ℕ) (κ : ℕ → ℕ) (j p : ℕ) :
    2 * highestWeightEntry (columnStageRank k t j) p
      (doubledColumnParameterAt k t long κ p) =
    doubledColumnParameterAt k t long κ p - twiceBlockEntry (columnStageRank k t j) p := by
  obtain ⟨u, hu⟩ := columnStageRank_even hk ht j
  obtain ⟨v, hv⟩ := hk
  obtain ⟨s, hs⟩ := ht
  simp only [highestWeightEntry, doubledColumnParameterAt, twiceBlockEntry]
  split_ifs <;> omega

/-- Dropping the first position of a positive-rank centred block raises the
remaining doubled entries by one. -/
lemma twiceBlockEntry_sub_one_eq_add_one {n : ℕ} (hn : 0 < n) (p : ℕ) :
    twiceBlockEntry (n - 1) p = twiceBlockEntry n (p + 1) + 1 := by
  simp only [twiceBlockEntry]
  omega

/-- At adjacent entries, the row highest weight exceeds the column highest weight by
the number of columns that keep their height. -/
lemma highestWeightEntry_doubledRowParameterAt_eq_add
    {k t halfGap : ℕ} (hk : 0 < k) (h_even : Even k) (h_odd : Odd t)
    (h_gap : k + t + 1 ≤ halfGap) (weight long m p : ℕ) :
    let κ := liftWeightAt weight halfGap
    highestWeightEntry (columnStageRank k t m - 1) p
        (doubledRowParameterAt k t (targetParameterAt k weight halfGap) κ p) =
      highestWeightEntry (columnStageRank k t m) (p + 1)
        (doubledColumnParameterAt k t long κ (p + 1)) + keptColumnsAt k t halfGap (p + 1) := by
  have h_param := doubledRowParameterAt_sub_doubledColumnParameterAt
    hk h_even h_odd h_gap weight long p
  have h_rank := columnStageRank_pos hk t m
  dsimp only at h_param ⊢
  simp only [highestWeightEntry, twiceBlockEntry_sub_one_eq_add_one h_rank]
  omega

/-- A highest-weight entry in the row space is the final column-space entry
plus the number of branched columns above the given row. -/
lemma highestWeightEntry_doubledRowParameterAt_eq_lastWeightEntryAt_add_sum
    {k t halfGap m : ℕ} (hk : 1 < k) (hm : 0 < m) (h_even : Even k) (h_t : Odd t)
    (h_gap : k + t + 1 ≤ halfGap) (weight long : ℕ) {p : ℕ}
    (hp : p < columnStageRank k t m - 1) :
    let rank := columnStageRank k t
    let κ := liftWeightAt weight halfGap
    let columns := columnCountAt k t (2 * halfGap) (κ 1) long
    let kept := keptColumnsAt k t halfGap
    highestWeightEntry (rank m - 1) p
        (doubledRowParameterAt k t (targetParameterAt k weight halfGap) κ p) =
      lastWeightEntryAt m (rank (m - 1)) (κ m) +
        (∑ u ∈ Ioo p (rank m - 1), branchingColumnsAt columns kept u : ℕ) := by
  intro rank κ columns kept
  have h_first : 2 * halfGap ≤ κ 1 := by
    simp only [κ, liftWeightAt, shiftedWeightAt]
    omega
  have h_kept : kept (rank m - 1) = 0 := keptColumnsAt_columnStageRank_sub_one h_t hm halfGap
  have h_rank : 0 < rank m := columnStageRank_pos (by omega) t m
  dsimp only [rank, kept] at h_kept h_rank
  have h_telescope : ∑ u ∈ Ioo p (rank m - 1), branchingColumnsAt columns kept u =
      ∑ u ∈ Ioo (p + 1) (rank m), columns u + kept (p + 1) := by
    simpa only [h_kept, Nat.sub_add_cancel h_rank, Ico_add_one_left_eq_Ioo, add_zero] using
      sum_branchingColumnsAt_columnCountAt_add_keptColumnsAt hk h_gap h_first long (u := p + 1) hp
  rw [highestWeightEntry_doubledRowParameterAt_eq_add (by omega) h_even h_t h_gap weight long m p,
    highestWeightEntry_eq_lastWeightEntryAt_add_sum_columnCountAt hk h_t h_gap long weight m
      (Nat.add_lt_of_lt_sub hp), h_telescope, Nat.cast_add, add_assoc]

/-- The division by two in the row highest weight is exact. -/
lemma two_mul_highestWeightEntry_doubledRowParameterAt
    {k t halfGap : ℕ} (hk : 0 < k) (h_even : Even k) (h_odd : Odd t)
    (h_gap : k + t + 1 ≤ halfGap) (weight long m p : ℕ) :
    let κ := liftWeightAt weight halfGap
    2 * highestWeightEntry (columnStageRank k t m - 1) p
        (doubledRowParameterAt k t (targetParameterAt k weight halfGap) κ p) =
      doubledRowParameterAt k t (targetParameterAt k weight halfGap) κ p -
        twiceBlockEntry (columnStageRank k t m - 1) p := by
  dsimp only
  rw [highestWeightEntry_doubledRowParameterAt_eq_add hk h_even h_odd h_gap weight long m p,
    mul_add, two_mul_highestWeightEntry_doubledColumnParameterAt h_even h_odd
      long (liftWeightAt weight halfGap) m (p + 1)]
  have h_param := doubledRowParameterAt_sub_doubledColumnParameterAt
    hk h_even h_odd h_gap weight long p
  have h_rank := columnStageRank_pos hk t m
  dsimp only at h_param
  rw [twiceBlockEntry_sub_one_eq_add_one h_rank]
  omega

end SchurModule

end
