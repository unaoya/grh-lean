module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-!
# The scalar bound for mean depth
-/

@[expose] public section

noncomputable section

/-- A bound for mean depth in terms of the number `N` of letters, the prime power `P`,
the rank `k`, the degree `n` and the block size `r`. The former `FrobeniusCycle.divisorConstant`
read `P` from a cycle. -/
def New.divisorConstant (N P k n r : ℕ) : ℝ :=
  N * n * (1 / (P : ℝ) ^ (2 * r) + r ^ 2 / (k * P))

/-- The bound for the mean depth is nonnegative. -/
lemma New.divisorConstant_nonneg (N P k n r : ℕ) : 0 ≤ divisorConstant N P k n r := by
  unfold divisorConstant
  positivity

end
