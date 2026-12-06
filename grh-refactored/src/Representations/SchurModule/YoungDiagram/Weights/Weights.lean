module

public import Representations.SchurModule.YoungDiagram.Indices.TargetParameter
public import Representations.SchurModule.YoungDiagram.Weights.WeightParameters

/-! # The branching exponent of the definite weights -/

open DiscreteSeries Finset

@[expose] public section


namespace SchurModule

/-- The initial block contributes twice the long-row excess. Each added block contributes
its length times minus twice the lift weight. -/
lemma sum_doubledColumnParameterAt (k t long j : ℕ) (weight : ℕ → ℕ) (hk : 0 < k) :
    ∑ p ∈ range (columnStageRank k t j), doubledColumnParameterAt k t long weight p =
      2 * (long : ℤ) - 2 * (t + 1) * ∑ i ∈ range j, (weight (i + 1) : ℤ) := by
  induction j with
  | zero =>
    have h_head (p : ℕ) (hp : p ∈ range k) :
        doubledColumnParameterAt k t long weight p =
          twiceBlockEntry k p + if p = 0 then 2 * (long : ℤ) else 0 :=
      ite_eq_left (mem_range.1 hp)
    simp [columnStageRank, sum_congr rfl h_head, sum_add_distrib, sum_twiceBlockEntry, hk]
  | succ j ih =>
    have h_block : ∑ b ∈ range (t + 1),
        doubledColumnParameterAt k t long weight (columnStageRank k t j + b) =
          -2 * (t + 1) * weight (j + 1) := by
      rw [sum_congr rfl (fun (b : ℕ) hb ↦ by
        simpa only [columnStageRank] using doubledColumnParameterAt_block k t long weight j (mem_range.1 hb)),
        sum_sub_distrib, sum_twiceBlockEntry, sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [columnStageRank_succ, sum_range_add, ih, h_block, sum_range_succ]
    ring

private lemma doubledRowParameterAt_rank_sub_one (k t j : ℕ) (target : ℕ → ℤ)
    (weight : ℕ → ℕ) (hk : 0 < k) :
    doubledRowParameterAt k t target weight (columnStageRank k t j - 1) = 2 * target (k - 1 + j) := by
  have h_rank := le_columnStageRank k t j
  have h_index : columnStageRank k t j - 1 + 1 - k = (t + 1) * j := by
    rw [columnStageRank, mul_comm]
    omega
  rw [doubledRowParameterAt, ite_eq_right (by omega), h_index, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ t.succ_pos]

private lemma doubledRowParameterAt_block (k t j : ℕ) (target : ℕ → ℤ)
    (weight : ℕ → ℕ) {b : ℕ} (hb : b < t) :
    doubledRowParameterAt k t target weight (columnStageRank k t j + b) =
      twiceBlockEntry t b - 2 * weight (j + 1) := by
  have h_rank := le_columnStageRank k t j
  have h_index : columnStageRank k t j + b + 1 - k = b + 1 + (t + 1) * j := by
    rw [columnStageRank, mul_comm]
    omega
  have h_mod : (b + 1 + (t + 1) * j) % (t + 1) = b + 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.succ_lt_succ hb)]
  have h_div : (b + 1 + (t + 1) * j) / (t + 1) = j := by
    rw [Nat.add_mul_div_left _ _ t.succ_pos, Nat.div_eq_of_lt (Nat.succ_lt_succ hb), zero_add]
  have h_not_lt : ¬ columnStageRank k t j + b + 1 < k := by omega
  simp [doubledRowParameterAt, h_index, h_not_lt,
    Nat.dvd_iff_mod_eq_zero, h_mod, h_div]

/-- Each stage contributes one doubled entry from the tail of the target parameter and
a block of length `t` centred at minus the lift weight. -/
lemma sum_doubledRowParameterAt (k t weight halfGap j : ℕ) (hk : 0 < k) (hk_even : Even k) :
    ∑ p ∈ range (columnStageRank k t j - 1), doubledRowParameterAt k t
        (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) p =
      -2 * ∑ i ∈ range j, (liftWeightAt weight halfGap (i + 1) - halfGap : ℤ) -
        2 * t * ∑ i ∈ range j, (liftWeightAt weight halfGap (i + 1) : ℤ) := by
  let param := doubledRowParameterAt k t (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
  induction j with
  | zero =>
    have h_head (p : ℕ) (hp : p ∈ range (k - 1)) :
        doubledRowParameterAt k t (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) p =
          twiceBlockEntry (k - 1) p := by
      have hp_lt : p + 1 < k := Nat.add_lt_of_lt_sub (mem_range.1 hp)
      obtain ⟨v, hv⟩ := hk_even
      rw [doubledRowParameterAt, ite_eq_left hp_lt, targetParameterAt, ite_eq_left hp_lt,
        twiceBlockEntry]
      omega
    simp [columnStageRank, sum_congr rfl h_head, sum_twiceBlockEntry]
  | succ j ih =>
    have h_rank : columnStageRank k t (j + 1) - 1 = columnStageRank k t j + t := by
      rw [columnStageRank_succ, ← add_assoc, Nat.add_sub_cancel]
    have h_first : ∑ p ∈ range (columnStageRank k t j), param p =
        ∑ p ∈ range (columnStageRank k t j - 1), param p + param (columnStageRank k t j - 1) := by
      rw [← sum_range_succ, Nat.sub_add_cancel (columnStageRank_pos hk t j)]
    have h_block : ∑ b ∈ range t, param (columnStageRank k t j + b) =
        -2 * t * liftWeightAt weight halfGap (j + 1) := by
      rw [sum_congr rfl (fun b hb ↦ doubledRowParameterAt_block _ _ _ _ _ (mem_range.1 hb)),
        sum_sub_distrib, sum_twiceBlockEntry, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [h_rank, sum_range_add, h_first]
    simp only [param] at ih h_block ⊢
    rw [ih, doubledRowParameterAt_rank_sub_one _ _ _ _ _ hk,
      targetParameterAt_sub_one_add _ _ _ _ hk, h_block, sum_range_succ, sum_range_succ]
    ring

/-- The centred blocks sum to zero. The difference of the sums of the highest weights is
the long-row excess minus one half-gap per stage. -/
lemma branchingWeightSumDiff_eq_firstRowExcess_sub
    (k t m weight halfGap long : ℕ) (column row : ℕ → ℤ) (hk : 0 < k) (hk_even : Even k)
    (h_column : ∀ p, 2 * column p =
      doubledColumnParameterAt k t long (liftWeightAt weight halfGap) p -
        twiceBlockEntry (columnStageRank k t m) p)
    (h_row : ∀ p, 2 * row p =
      doubledRowParameterAt k t (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) p -
        twiceBlockEntry (columnStageRank k t m - 1) p) :
    branchingWeightSumDiff (columnStageRank k t m) column row = (long : ℤ) - m * halfGap := by
  have h_params : 2 * branchingWeightSumDiff (columnStageRank k t m) column row =
      (∑ p ∈ range (columnStageRank k t m), doubledColumnParameterAt k t long (liftWeightAt weight halfGap) p) -
        ∑ p ∈ range (columnStageRank k t m - 1), doubledRowParameterAt k t
          (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) p := by
    simp only [branchingWeightSumDiff, mul_sub, mul_sum, h_column, h_row, sum_sub_distrib,
      sum_twiceBlockEntry, sub_zero]
  rw [sum_doubledColumnParameterAt _ _ _ _ _ hk, sum_doubledRowParameterAt _ _ _ _ _ hk hk_even,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h_params
  linarith

/-- The exponent is the last entry plus the number of columns that lose a box. -/
lemma branchingWeightSumDiff_eq_sum_columnLoss (n : ℕ)
    (column row : ℕ → ℤ) (columns kept : ℕ → ℕ) (last : ℤ) (hn : 0 < n)
    (h_row : ∀ p, row p = column (p + 1) + kept (p + 1))
    (h_column : column 0 = last + (∑ u ∈ Ioo 0 n, columns u : ℕ))
    (h_kept : ∀ u, kept u ≤ columns u) :
    branchingWeightSumDiff n column row = (∑ u ∈ Ioo 0 n, (columns u - kept u) : ℕ) + last := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hn
  have h_pair : branchingWeightSumDiff (N + 1) column row =
      column 0 - ∑ p ∈ range N, (kept (p + 1) : ℤ) := by
    simp [branchingWeightSumDiff, sum_range_succ', h_row, sum_add_distrib]
  have h_shift : ∑ p ∈ range N, (kept (p + 1) : ℤ) =
      ∑ u ∈ Ioo 0 (N + 1), (kept u : ℤ) := by
    rw [← Ico_add_one_left_eq_Ioo, ← sum_Ico_add', range_eq_Ico]
  push_cast [h_pair, h_shift, h_column, h_kept, sum_sub_distrib]
  ring

/-- The sum of the exponents counts one long-row excess at each selected place and
subtracts the half-gaps at every place. -/
lemma sum_branchingWeightSumDiff_eq {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (places : Finset Φ) (a m halfGap n : ℕ) (column row : Φ → ℕ → ℤ)
    (h_exponent : ∀ τ, branchingWeightSumDiff n (column τ) (row τ) =
      (firstRowExcessAt places a τ : ℤ) - m * halfGap) :
    (∑ τ : Φ, branchingWeightSumDiff n (column τ) (row τ) : ℝ) =
      #places * a - Fintype.card Φ * (m * halfGap) := by
  simp [h_exponent, firstRowExcessAt, sum_sub_distrib]

end SchurModule
