module

public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.Chains.CentralProjection
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import MainProof.Data.Defs
public import AutomorphicTheory.AutomorphicForm.General.LevelTrace
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.Ranks
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincare
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import MainProof.Data.ThetaLifts
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaLift.Weil.SeesawNormalization
public import MainProof.Data.Sizes.LevelPrimes
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincareNorm

/-! # PoincareMap -/

/-! ## ポアンカレ写像 -/

section GoodProjection

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The map `|𝖦| · e₀ ∘ ρ(s)` sends a form of principal level on `Y₀` to the image of
the idempotent `e₀`. Here `ρ` is the principal-level action of the chosen finite group `𝖦`. -/
abbrev goodProjTranslate (s : D.chosenGL) :
    ↥(D.PrincipalForm (D.spaceY 0)) →ₗ[ℂ]
      LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) :=
  ThetaLift.scaledCentralProjectionTranslate (D.principalRep (D.spaceY 0)) D.e₀ s

end AdmissibleData
end
end

end GoodProjection

section PoincareMap

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open MeasureTheory ComplexConjugate
noncomputable section
section

namespace AdmissibleData
variable {P : Parameters} (D : AdmissibleData P) (g : GInf D.E (D.signsY 0))
  (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ)

/-- The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form
`t`: the form `𝒫 φ` represents the Bessel period of `φ`. The measure on `[R₀]` is `besselMeasure`;
another Haar measure on `R₀(𝔸)` would multiply `𝒫` by a positive constant, which can be absorbed
in `t`. -/
def poincareAt (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) :
    D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := by
  letI : FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0)) :=
    inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0)))
  exact (D.gradingY 0).besselRieszMap (odd_two_mul_add_one D.ϱ)
    D.SourceForm (D.PrincipalForm (D.spaceY 0)) g t

end AdmissibleData

end

end
end

end PoincareMap

section UpperBoundProjectedPoincare

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : AdmissibleData P)

variable (g₀ : GInf D.E (D.signsY 0))
  (t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) (scale : ℂˣ)

/-- Apply the Poincaré map at the real point `g₀` with the coefficient `t₀` to a ramified source
form divided by `scale`. Then project its translate by `s` onto the good forms and multiply by
the order of the chosen residue group. -/
def projectedPoincareAt (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.TargetForm :=
  projectedPoincareMapAt (D.poincareAt g₀ t₀) (D.goodProjTranslate s) D.RamifiedSourceForm scale

end AdmissibleData

end
end

end UpperBoundProjectedPoincare

/-! ## 射影と類の数 -/

section ProjectedPoincare

open AutomorphicForm CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

open LevelPlaces.LevelForm in
/-- The class count for the last level times the fourth power of the chosen group order. -/
def projectedPoincareClassFactor : ℝ :=
  UnitaryGroups.Space.projectedPoincareClassFactor
    (blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
      (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)) (Nat.card D.chosenGL)

lemma projectedPoincareClassFactor_pos : 0 < D.projectedPoincareClassFactor :=
  mul_pos (Nat.cast_pos.2 Nat.card_pos) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)

open Seesaw in
/-- A unit `scale` normalizes the seesaw identity for the source coefficient `t` and point `g`
when it gives the identity for every tame character with admissible coefficients
and an invariant glued tensor. -/
def IsSeesawScale {P : Parameters} {D : AdmissibleData P}
    (t : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (scale : ℂˣ) : Prop :=
  SeesawScaleOfComposites (fun ϑ (φ : D.RamifiedSourceForm) ↦ lowerChain ϑ (D.poincareAt g t φ))
    (fun ϑ Ψ (φ : D.RamifiedSourceForm) ↦ compositeLift ϑ Ψ φ)
    (fun ϑ Ψ ↦
      IsAdmissibleCoeffs
        (ThetaLift.Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) ∩
          ThetaLift.Seesaw.translationsSupportedOn D.X
            {w : FinPlace D.E | ↑(D.M * ϑ.normQ) ∈ w.asIdeal})
        ϑ.normQ 1 (ϑ.Q = ∅)
        (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ) Ψ ∧
      IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1)
        (ThetaLift.Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
          (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
          (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ)) scale

end AdmissibleData
end
end

end ProjectedPoincare

section ShortProjectedLiftBound

open CyclotomicTower Real Finset

@[expose] public section

namespace AdmissibleData

/-- The short form's logarithmic squared-norm bound after the lift and projection. -/
noncomputable abbrev shortProjectedLiftLogNormSqBound {P : Parameters} (D : AdmissibleData P)
    (B : ℝ) : ℝ :=
  D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + B + D.compositeLiftLogError +
    log D.projectedPoincareClassFactor

end AdmissibleData

end

end ShortProjectedLiftBound
