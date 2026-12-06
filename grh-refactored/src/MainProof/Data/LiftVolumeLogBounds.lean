module

public import MainProof.Data.TargetFormDimension
public import MainProof.Data.RegularTwistLogBounds
public import MainProof.Data.MainPairInverseRatioLogError
public import KeyTheorems.ChainVolume.MainPairFiniteBounds
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import MainProof.LowerBound.NormalizedChainVolume.NearPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import MainProof.Data.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import MainProof.Data.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.Exchange.NumberTheory.Twists.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import KeyTheorems.ChainVolume.HeckeValues.TestFormPairings
public import MainProof.LowerBound.NormalizedChainVolume.HeckeValueFactors
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import KeyTheorems.ChainVolume.HeckeValues.MainPairReciprocal
public import KeyTheorems.ChainVolume.ChainVolumeBounds

/-!
# Logarithmic allowances for lift volumes

The volume product formula uses the comparison-operator allowance, the determinant
ratio errors, and the primewise bound for the reciprocal of the chain volume.
-/

open CyclotomicTower Real

@[expose] public section

open GoodTwists

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters}

/-- The archimedean logarithmic bound for the comparison operator is
`3 * (D.f * D.m * D.b * D.logB ^ 2)`. -/
noncomputable abbrev comparisonOperatorArchLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.comparisonOperatorArchLogBound D.f D.m D.b D.logB

/-- The logarithmic errors from the comparison determinant and the Hecke-value ratios
for one lift, per dimension. -/
noncomputable def liftDeterminantRatioLogError (D : AdmissibleData P) : ℝ :=
  (D.comparisonOperatorArchLogBound + D.r * D.projectionDenominatorLogBudget) +
    (10 * D.m * D.x₁ + D.k * D.mainPairInverseRatioLogError)

/-- The summed logarithmic bound for the scalar in the chain determinant ratio, before raising it to the
target dimension. There are `m.choose 2` pairs and at most `t` factors per pair. -/
noncomputable def chainDeterminantRatioScalarLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.chainRatioScalarLogBound D.m D.t D.x₁

/-- The logarithmic bound for the chain reciprocal at a good twist at `p`. -/
noncomputable abbrev chainReciprocalLocalLogBound (D : AdmissibleData P) (p : ℕ) : ℝ :=
  ThetaLift.chainReciprocalLocalLogBound D.targetDim D.m D.t (D.regularRatioLogBound p)
    (ThetaLift.liftReciprocalLocalLogBound D.targetDim D.r D.k D.m
      (D.regularProjectionLogBound p) (D.mainPairProjectionPairingLogBound p) (D.regularRatioLogBound p)
      (ThetaFunction.localPrimeSumTotal P.d p (fun e ↦ D.placeOfInt (-p ^ e)) D.weight * log p))

end AdmissibleData
