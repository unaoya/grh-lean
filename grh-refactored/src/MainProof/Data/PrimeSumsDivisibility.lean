module

public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.General.GaugeLatticeSum
public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.MarkedPlaces
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.CyclotomicPlaceOrder
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts
public import MainProof.LowerBound.NormalizedChainVolume.NearPairs
public import MainProof.Data.PrimeLossBounds
public import AutomorphicTheory.ThetaLift.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import AutomorphicTheory.ThetaLift.Divisibility.RestrictedChainValuation
public import AutomorphicTheory.ThetaLift.Kernels.SplitHecke
public import AutomorphicTheory.ThetaLift.UpperRow.HeckeTransfer
public import Representations.SchurModule.YoungDiagram.General.SourceBoxCounts
public import AutomorphicTheory.ThetaLift.Divisibility.NeighborLiftValuation
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes
public import Representations.SchurModule.YoungDiagram.Sizes.MarkedDiagramCounts
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
public import AutomorphicTheory.ThetaLift.Divisibility.PrimeLossTotals
public import Foundations.Analysis.General.Analysis.HarmonicSums

/-!
# Divisibility exponents in the prime sums

The allowed loss and rounded gain are shared by the local bound on target minors and the main
inequality.

## Relation to the literature

Source: new.
The rounding uses the loss bound for the three kinds of prime in this proof.
-/

open CyclotomicTower Real

@[expose] public section

open ThetaLift

open Selmer

noncomputable section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

open scoped Classical in
/-- The allowed loss is `primeLossByKind` for the standard data, with diagram error
`D.x ^ 60` bounding `D.x ^ 42 + D.n (j + 1) * D.gap` at each column stage. -/
def allowedLoss (p : ℕ) : ℝ :=
  primeLossByKind D.smallNonsplitPrimes D.IsExceptional D.N
    (fun p ↦ ordinaryPrimeLoss (E := D.E) P.d p D.m (fun j ↦ D.n (j + 1))
      D.liftColumnCounts
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) D.x₁ (D.x ^ 60)
      (D.m * ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅ (fun e ↦ D.placeOfInt (-p ^ e))))
    (fun p hp ↦
      letI : Fact p.Prime := ⟨ThetaFunction.prime_of_mem_smallNonsplitPrimes hp⟩
      D.exceptionalPrimeLoss p)
    D.levelPrimeLoss p

/-- The integer `g_p = ⌊gain_p - err_p⌋`. -/
def gainExponent (p : ℕ) : ℤ :=
  ⌊ThetaFunction.gainAtPrime P.d p D.m D.k D.a D.aPlaces (fun e ↦ D.placeOfInt (-p ^ e)) D.weight
    - D.allowedLoss p⌋

end AdmissibleData

end
