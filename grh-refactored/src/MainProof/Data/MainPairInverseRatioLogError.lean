module

public import AutomorphicTheory.ThetaLift.DescentPair.MainPairInverseRatioLogError
public import MainProof.Data.Sizes.RegularFamilyBudget

/-! # The standard logarithmic allowance in a main-pair inverse ratio -/

open CyclotomicTower

@[expose] public section


noncomputable section

namespace AdmissibleData

variable {P : Parameters}

/-- The logarithmic errors for the untwisted norm, projection denominators, two auxiliary
ratios and the two conjugate test-form multipliers in the inverse ratio of one main pair. -/
def mainPairInverseRatioLogError (D : AdmissibleData P) : ℝ :=
  ThetaLift.mainPairInverseRatioLogError (D.x ^ 33 + 8 * D.f)
    D.projectionDenominatorLogBudget D.x₁ (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)

end AdmissibleData

end
