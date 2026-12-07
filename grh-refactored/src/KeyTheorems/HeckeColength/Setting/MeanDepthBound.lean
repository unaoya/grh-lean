module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-!
# The scalar bound for mean depth

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

@[expose] public section

noncomputable section

/-- A bound for mean depth in terms of the number `N` of letters, the prime power `P`,
the rank `k`, the degree `n` and the block size `r`. The former `FrobeniusCycle.divisorConstant`
read `P` from a cycle. -/
def HeckeColength.divisorConstant (N P k n r : ℕ) : ℝ :=
  N * n * (1 / (P : ℝ) ^ (2 * r) + r ^ 2 / (k * P))

/-- The bound for the mean depth is nonnegative. -/
lemma HeckeColength.divisorConstant_nonneg (N P k n r : ℕ) : 0 ≤ divisorConstant N P k n r := by
  unfold divisorConstant
  positivity

/-- A bound for the mean elementary-divisor exponent from the two end matrices and the
middle near inverse. The Frobenius exponent is `e`, and the multinomial exponent is
`k ^ 2 * (e * N)`. -/
def HeckeColength.elementaryDivisorConstant (N P k n r e : ℕ) : ℝ :=
  divisorConstant N P k n r + 2 * ((N * (k ^ 2 * (e * N)) : ℕ) : ℝ)

/-- The colength exponent per dimension of the product over the marked places across `m`
lifts, with a common `divisorBound` and collision allowance at each mark. -/
def Finset.markedElementaryDivisorLoss {I : Type*} (marks : Finset I) (m f collision : ℕ)
    (divisorBound : ℝ) : ℝ :=
  m * marks.card * (divisorBound + 1 / (m ^ 2 * f) * collision)

end
