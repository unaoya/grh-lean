module

public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Denominator of a critical-pair lift

For a critical pair `p` at level `M`, the denominator is
`M ^ (2 * f * (2 * p.z)) * (M * d) ^ p.rowLengthSum`.

## Main definitions and results

* `ClassField.CriticalPair.liftDenominator` gives this natural-number denominator.
* `ClassField.CriticalPair.log_groupOrder_mul_liftDenominator_sq` computes the logarithm
  after squaring the denominator and multiplying by the stabilizer-order multiple `A`
  when the pair has empty rows.

Notions from other files:

* `ClassField.CriticalPair.HasEmptyRow` requires the row lengths to vanish and the rank
  to equal twice the critical point.

## Relation to the literature

Source: undetermined.
-/

open Fintype NumberFields Real

@[expose] public section


noncomputable section

namespace ClassField.CriticalPair

variable {E : Type} [Field E] [CMType E]
  {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}

/-- A denominator for a lift at level `M`, where `f` is the number of infinite places,
`d` the prime of the quadratic field and `p.z` the critical point. -/
protected def liftDenominator (p : CriticalPair E allowed pointUpper weightUpper) (M f d : ℕ) : ℕ :=
  M ^ (2 * f * (2 * p.z)) * (M * d) ^ p.rowLengthSum

/-- The logarithm of the integral multiplier for a flat pair, whose lift denominator is
`M ^ (4 * f * p.z)`. -/
lemma log_groupOrder_mul_liftDenominator_sq {E n : Type}
    [Field E] [CMType E] [Fintype n]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    {p : CriticalPair E allowed pointUpper weightUpper}
    (hp : p.HasEmptyRow n) (M f d A : ℕ) [NeZero M] [NeZero A] :
    log (A * p.liftDenominator M f d ^ 2) = log A + 8 * f * p.z * log M := by
  simp [ClassField.CriticalPair.liftDenominator, hp, log_mul, NeZero.ne]
  ring

end ClassField.CriticalPair
