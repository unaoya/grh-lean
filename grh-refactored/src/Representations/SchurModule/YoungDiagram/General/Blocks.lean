module

public import Foundations.LinearAlgebra.Speed

/-! # Entries of centred blocks -/

open MatrixAlgebra

@[expose] public section


namespace SchurModule

open Finset

/-- Twice the entry `p` of the block `[n] = ((n - 1) / 2, (n - 3) / 2, …, (1 - n) / 2)`. -/
def twiceBlockEntry (n p : ℕ) : ℤ := n - 1 - 2 * p

/-- The entries of the block `[n]` have sum `0`. -/
lemma sum_twiceBlockEntry (n : ℕ) : ∑ p ∈ range n, twiceBlockEntry n p = 0 := by
  have h_gauss : (∑ p ∈ range n, (p : ℤ)) * 2 = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ n =>
      have h_nat : (∑ p ∈ range n.succ, p) * 2 = n.succ * n := by
        simpa using sum_range_id_mul_two n.succ
      have h_int : (∑ p ∈ range n.succ, (p : ℤ)) * 2 = (n.succ : ℤ) * n := by
        rw [← Nat.cast_sum]
        exact_mod_cast h_nat
      simpa only [Nat.cast_succ, add_sub_cancel_right] using h_int
  simp only [twiceBlockEntry, sum_sub_distrib, sum_const, card_range, ← mul_sum, nsmul_eq_mul]
  linarith

end SchurModule
