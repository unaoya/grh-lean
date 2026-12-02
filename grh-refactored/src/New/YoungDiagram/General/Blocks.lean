module

public import Lib.Speed

/-! # Entries of centred blocks -/

@[expose] public section

namespace New

open Finset

/-- Twice the entry `p` of the block `[n] = ((n - 1) / 2, (n - 3) / 2, …, (1 - n) / 2)`. -/
def twiceBlockEntry (n p : ℕ) : ℤ := n - 1 - 2 * p

/-- The entries of the block `[n]` have sum `0`. -/
lemma sum_twiceBlockEntry (n : ℕ) : ∑ p ∈ range n, twiceBlockEntry n p = 0 := by
  have h_gauss : (∑ p ∈ range n, (p : ℤ)) * 2 = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih => grind [sum_range_succ]
  simp only [twiceBlockEntry, sum_sub_distrib, sum_const, card_range, ← mul_sum, nsmul_eq_mul]
  linarith

end New
