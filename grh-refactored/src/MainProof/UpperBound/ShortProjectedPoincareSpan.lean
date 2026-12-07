module

public import MainProof.Data.ShortProjectedLiftBound

import MainProof.Data.GoodCentralProjection
import MainProof.Data.RowChainLift
public import MainProof.Data.RowChain

public import MainProof.Data.CompositeLiftBounds
public import MainProof.Data.TerminalBranching
public import MainProof.Data.PrimeLosses
public import MainProof.Data.ProjectedPoincare
public import MainProof.Data.RamificationProjection
public import MainProof.Data.SourceForms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamifiedShortSpanning
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincareNorm
public import MainProof.Data.UpperBoundProjectedPoincare
public import AutomorphicTheory.ThetaLift.Size.CompositeLiftSize
public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Size.ChainSize
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Chains.CompositeLogErrors
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.DirichletL.LegendrePrimeSum
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum
public import AutomorphicTheory.ThetaLift.Chains.ProjectedLiftSpanning

public import MainProof.UpperBound.ShortProjectedPoincareSpan.Spanning
public import MainProof.Data.Defs
public import MainProof.Data.GoodTypes
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.GridNodes
public import MainProof.Data.PrincipalForms
public import MainProof.Data.RowIndices
public import MainProof.Data.RowLiftData
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.WeightParameters
public import MainProof.UpperBound.ShortProjectedPoincareSpan.Growth

/-!
# Integral ramified forms with bounded projected lifts

The ramified source is spanned by integral forms whose projected lifts satisfy
the archimedean bound for every translate.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters UnitaryGroups.Space Stirling

variable {P : Parameters} (D : AdmissibleData P)

variable {scale : ℂˣ}

variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

include h_scale in
open NumberField in
/-- If `D.shortSpanningThreshold ≤ exp B`, the forms in `D.integralRamified` satisfying
`(D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
exp (D.shortProjectedLiftLogNormSqBound B)` for every `s` and `σ` span
`D.RamifiedSourceForm`. -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
        exp (D.shortProjectedLiftLogNormSqBound B)} = ⊤ := by
  classical
  refine eq_top_mono (span_mono ?_) (D.span_integral_at_primes_with_short_projected_normSq_le h_scale B hB)
  rintro φ ⟨hInt, hBound⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, hInt ι.1⟩
  calc
    _ ≤ D.projectedPoincareClassFactor * exp (D.shortRestrictedCompositeLiftLogNormSqBound B) := hBound s σ
    _ = exp (D.shortRestrictedCompositeLiftLogNormSqBound B + log D.projectedPoincareClassFactor) := by
      rw [exp_add (D.shortRestrictedCompositeLiftLogNormSqBound B) (log D.projectedPoincareClassFactor),
        exp_log D.projectedPoincareClassFactor_pos, mul_comm]
    _ = _ := by rw [D.shortRestrictedCompositeLiftLogNormSqBound_add_log_classFactor]

end AdmissibleData

end
