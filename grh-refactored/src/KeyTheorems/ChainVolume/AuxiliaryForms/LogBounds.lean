module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic norm bounds for auxiliary forms

These expressions bound the conjugate norms of the auxiliary forms and the
inverse of the normalization scalar.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace ThetaLift

/-- The logarithmic bound for the conjugates of an auxiliary form's squared norm. -/
noncomputable def auxiliaryFormLogNormSqBound (x b : ℝ) : ℝ :=
  x ^ 99 + x ^ 202 * b ^ 2

/-- `auxiliaryScalarInverseNormSqLogBound m t x₁ = 2 * (m * m * (t * x₁))`
bounds the logarithm of the squared norm of the inverse auxiliary scalar. -/
noncomputable def auxiliaryScalarInverseNormSqLogBound (m t : ℕ) (x₁ : ℝ) : ℝ :=
  2 * (m * m * (t * x₁))

end ThetaLift
