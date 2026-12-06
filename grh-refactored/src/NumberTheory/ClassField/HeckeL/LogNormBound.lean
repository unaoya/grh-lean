module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# The logarithmic Euler-product bound

## Main definitions and results

The bound `2 * [E : ℚ] * 2 ^ (2 - k)` controls the absolute logarithm of the
modulus of an Euler product for coefficients of modulus at most one and `k ≥ 2`.

## Notions from other files

`ClassField.eulerProd_ne_zero_and_abs_log_norm_le` proves the estimate using this expression.

## Relation to the literature

Source: undetermined.
-/

open Module

@[expose] public section

noncomputable section

/-- The bound `2 * [E : ℚ] * 2 ^ (2 - k)` at the integer argument `k`. -/
def ClassField.pairLiftEulerLogBound (E : Type) [Field E] [NumberField E] (k : ℕ) : ℝ :=
  2 * (finrank ℚ E : ℝ) * (2 : ℝ) ^ (2 - (k : ℝ))

end
