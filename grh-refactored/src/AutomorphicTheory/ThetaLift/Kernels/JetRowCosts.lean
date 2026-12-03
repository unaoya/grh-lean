module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic costs of the jet orders in theta kernels

One row of length `r` contributes a factorial and a power of the ratio of
level to period. The additional cost uses the number of extra boxes in that row.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

noncomputable section

namespace ThetaLift

open Finset Nat Real

/-- The logarithmic jet cost of a row of length `r` at level-to-period ratio `q`. -/
def jetRowSize (q : ℝ) (r : ℕ) : ℝ :=
  Real.log r.factorial + r * Real.log q

private theorem log_factorial_le_of_le_add {l r e : ℕ} (hl : l ≤ r + e) :
    Real.log l ! ≤ Real.log r ! + e * Real.log (↑(r + e) + 1) := by
  have h_fact : l ! ≤ r ! * (r + e + 1) ^ e := calc
    l ! ≤ (r + e)! := factorial_le hl
    _ = r ! * (r + 1).ascFactorial e := (factorial_mul_ascFactorial r e).symm
    _ ≤ _ := by grw [ascFactorial_le_pow_add, (r + e).le_succ]
  simpa (disch := positivity) [log_mul] using log_le_log (by positivity) (cast_le.2 h_fact)

/-- At ratio at least one, a row of length at most `r + e` costs the jet of
length `r` plus the cost of at most `e` added boxes. -/
theorem jetRowSize_le_add {q : ℝ} (hq : 1 ≤ q) {l r e : ℕ} (hl : l ≤ r + e) :
    jetRowSize q l ≤ jetRowSize q r + (Real.log (↑(r + e) + 1) + Real.log q) * e := by
  have h_linear : l * Real.log q ≤ (r + e) * Real.log q :=
    mul_le_mul_of_nonneg_right (mod_cast hl) (log_nonneg hq)
  unfold jetRowSize
  linarith [log_factorial_le_of_le_add hl]

/-- In the first row, combining the long and short lengths costs the sum of
their separate costs plus the logarithmic factorial increment. -/
theorem jetRowSize_add_le (q : ℝ) (long short : ℕ) :
    jetRowSize q (long + short) ≤ jetRowSize q long + jetRowSize q short +
      Real.log (↑(long + short) + 1) * short := by
  have h_log := log_factorial_le_of_le_add (r := long) (e := short) le_rfl
  unfold jetRowSize
  push_cast at h_log ⊢
  linarith [log_natCast_nonneg short.factorial]

/-- The row costs below rank `n` have one long contribution and `k` short
contributions. The extra cost is summed with each row's own length and allowance. -/
theorem sum_jetRowSize_le_of_rowBounds {q : ℝ} (hq : 1 ≤ q)
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (long short : ℕ)
    (rows extra : ℕ → ℕ)
    (h_rows : ∀ i < n, rows i ≤ (if i = 0 then long else 0) +
      (if i < k then short else 0) + extra i) :
    ∑ i ∈ range n, jetRowSize q (rows i) ≤ jetRowSize q long + k * jetRowSize q short +
      Real.log (↑(long + short) + 1) * short +
      ∑ i ∈ range n, (Real.log (↑((if i = 0 then long else 0) +
        (if i < k then short else 0) + extra i) + 1) + Real.log q) * extra i := by
  let base (i : ℕ) := (if i = 0 then long else 0) + (if i < k then short else 0)
  have h_base (i : ℕ) :
      base i = if i = 0 then long + short else if i < k then short else 0 := by
    obtain rfl | hi := i.eq_zero_or_pos
    · simp [base, hk]
    · simp [base, hi.ne']
  have hn : 0 < n := hk.trans_le hkn
  have h_size_zero : jetRowSize q 0 = 0 := by simp [jetRowSize]
  have h_main : ∑ i ∈ range n, jetRowSize q (base i) =
      jetRowSize q (long + short) + (k - 1 : ℕ) * jetRowSize q short := by
    simp [h_base, apply_ite (jetRowSize q), h_size_zero, sum_ite, filter_eq', filter_ne',
      ← Nat.Ico_zero_eq_range, hn, hk, hkn]
  calc
    _ ≤ ∑ i ∈ range n, (jetRowSize q (base i) +
        (Real.log (↑(base i + extra i) + 1) + Real.log q) * extra i) :=
      sum_le_sum fun i hi ↦ jetRowSize_le_add hq (h_rows i (mem_range.1 hi))
    _ ≤ _ := by
      rw [sum_add_distrib, h_main]
      have hk₁ : 1 ≤ k := hk
      have hk_cast : ((k - 1 : ℕ) : ℝ) = k - 1 := by
        simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hk₁)
      rw [hk_cast]
      have h_add := jetRowSize_add_le q long short
      dsimp only [base]
      linarith only [h_add]

/-- For one stage and place, uniform bounds on the row lengths, their excess, and
the number of rows bound the cost of all extra boxes. -/
theorem sum_jetRowSize_le_of_excess_bounds {q : ℝ} (hq : 1 ≤ q)
    {n k rankBound lengthBound shortBound excessBound : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hn : n ≤ rankBound) (long short : ℕ) (hShort : short ≤ shortBound)
    (row excess : ℕ → ℕ)
    (hRows : ∀ i < n, row i ≤ (if i = 0 then long else 0) + (if i < k then short else 0) + excess i)
    (hLength : ∀ i < n, (if i = 0 then long else 0) + (if i < k then short else 0) + excess i ≤
      lengthBound)
    (hExcess : ∀ i < n, excess i ≤ excessBound) :
    ∑ i ∈ range n, jetRowSize q (row i) ≤ jetRowSize q long + k * jetRowSize q short +
      (Real.log (↑lengthBound + 1) + Real.log q) * (shortBound + rankBound * excessBound : ℝ) := by
  let cost := Real.log (↑lengthBound + 1) + Real.log q
  have hCost : 0 ≤ cost := add_nonneg (log_nonneg (le_add_of_nonneg_left (by positivity))) (log_nonneg hq)
  have hFirst : long + short + excess 0 ≤ lengthBound := by
    simpa [hk] using hLength 0 (hk.trans_le hkn)
  have hLog (x : ℕ) (hx : x ≤ lengthBound) : Real.log (↑x + 1) ≤ Real.log (↑lengthBound + 1) :=
    log_le_log (by positivity) (add_le_add (Nat.cast_le.2 hx) le_rfl)
  have hFirstCost : Real.log (↑(long + short) + 1) * short ≤ cost * shortBound :=
    mul_le_mul ((hLog _ (by omega)).trans (le_add_of_nonneg_right (log_nonneg hq)))
      (Nat.cast_le.2 hShort) (Nat.cast_nonneg _) hCost
  have hExtra : (∑ i ∈ range n, (Real.log (↑((if i = 0 then long else 0) +
      (if i < k then short else 0) + excess i) + 1) + Real.log q) * excess i) ≤
        cost * (rankBound * excessBound) := by
    calc
      _ ≤ ∑ _ ∈ range n, cost * excessBound := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi' := mem_range.1 hi
        exact mul_le_mul (add_le_add (hLog _ (hLength i hi')) le_rfl)
          (Nat.cast_le.2 (hExcess i hi')) (Nat.cast_nonneg _) hCost
      _ = cost * (n * excessBound) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (Nat.cast_nonneg _)) hCost
  calc
    _ ≤ _ := sum_jetRowSize_le_of_rowBounds hq hk hkn long short row excess hRows
    _ ≤ jetRowSize q long + k * jetRowSize q short + cost * shortBound + cost * (rankBound * excessBound) :=
      add_le_add (add_le_add le_rfl hFirstCost) hExtra
    _ = _ := by rw [mul_add]; ring

/-- Sum the uniform excess cost over the stages and places. The nominal length
at each place contributes once as a long row and `k` times as a short row. -/
theorem sum_stage_jetRowSize_le_of_excess_bounds {Place : Type*} [Fintype Place]
    {q : ℝ} (hq : 1 ≤ q) {m k rankBound lengthBound shortBound excessBound : ℕ}
    (hk : 0 < k) (rank : ℕ → ℕ) (long short : Place → ℕ) (row excess : ℕ → Place → ℕ → ℕ)
    (hRankLower : ∀ j < m, k ≤ rank j) (hRankUpper : ∀ j < m, rank j ≤ rankBound)
    (hShort : ∀ τ, short τ ≤ shortBound)
    (hRows : ∀ j < m, ∀ τ i, i < rank j → row j τ i ≤
      (if i = 0 then long τ else 0) + (if i < k then short τ else 0) + excess j τ i)
    (hLength : ∀ j < m, ∀ τ i, i < rank j →
      (if i = 0 then long τ else 0) + (if i < k then short τ else 0) + excess j τ i ≤ lengthBound)
    (hExcess : ∀ j < m, ∀ τ i, i < rank j → excess j τ i ≤ excessBound) :
    (∑ j ∈ range m, ∑ τ, ∑ i ∈ range (rank j), jetRowSize q (row j τ i)) ≤
      m * ((∑ τ, jetRowSize q (long τ)) + k * ∑ τ, jetRowSize q (short τ)) +
        m * Fintype.card Place * ((Real.log (↑lengthBound + 1) + Real.log q) *
          (shortBound + rankBound * excessBound : ℝ)) := by
  let cost := (Real.log (↑lengthBound + 1) + Real.log q) * (shortBound + rankBound * excessBound : ℝ)
  calc
    _ ≤ ∑ j ∈ range m, ∑ τ, (jetRowSize q (long τ) + k * jetRowSize q (short τ) + cost) := by
      refine sum_le_sum fun j hj ↦ sum_le_sum fun τ _ ↦ ?_
      have hj' := mem_range.1 hj
      exact sum_jetRowSize_le_of_excess_bounds hq hk (hRankLower j hj') (hRankUpper j hj')
        (long τ) (short τ) (hShort τ) (row j τ) (excess j τ) (hRows j hj' τ) (hLength j hj' τ)
        (hExcess j hj' τ)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, Finset.card_univ, card_range, nsmul_eq_mul, cost]
      ring

end ThetaLift
