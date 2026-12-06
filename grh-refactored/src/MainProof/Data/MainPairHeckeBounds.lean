module

public import MainProof.Data.TargetFormDimension
public import KeyTheorems.ChainVolume.ChainVolumeBounds
public import MainProof.Data.LiftVolumeLogBounds

/-!
# Main-pair Hecke bounds for the chain volume

The base Hecke bound and jet cost give the archimedean logarithmic bound for the
chain reciprocal.
-/

open CyclotomicTower

@[expose] public section

open GoodTwists

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters}

/-- The base logarithmic bound for a main Hecke pair,
`x ^ 33 + 8 * f + 2 * (f * m / k * b + 3 * x ^ 34)`.
It adds the denominator and Euler allowance to twice the coefficient allowance. -/
noncomputable abbrev mainPairBaseHeckeLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.mainPairBaseHeckeLogBound D.x D.b D.f D.m D.k

/-- The jet cost subtracted from the main Hecke log bound, `∑ τ, D.jetSize (D.weight τ)`. -/
noncomputable abbrev mainPairHeckeJetLog (D : AdmissibleData P) : ℝ :=
  ThetaLift.mainPairHeckeJetLog D.weight D.jetSize

/-- The logarithmic bound for the chain reciprocal at an archimedean embedding. -/
noncomputable abbrev chainReciprocalArchLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.chainReciprocalArchLogBound D.m D.targetDim D.comparisonOperatorArchLogBound
    (D.k * (D.mainPairBaseHeckeLogBound - D.mainPairHeckeJetLog))

/-- The archimedean chain bound uses the base main Hecke allowance minus the jet cost,
multiplied by the number of main Hecke indices counted with multiplicity. -/
theorem chainReciprocalArchLogBound_eq_mainPairHecke (D : AdmissibleData P) :
    D.chainReciprocalArchLogBound =
      ThetaLift.chainReciprocalArchLogBound D.m D.targetDim D.comparisonOperatorArchLogBound
        (D.k * (D.mainPairBaseHeckeLogBound - D.mainPairHeckeJetLog)) := rfl

end AdmissibleData
