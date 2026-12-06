module

public import MainProof.Data.RowChain

public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaLift.Weil.SeesawNormalization
public import MainProof.Data.PoincareMap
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
public import MainProof.Data.RamificationProjection
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import MainProof.Data.RowLiftData
public import MainProof.Data.Forms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces
public import MainProof.Data.TargetParameter
public import MainProof.Data.TwistLevelPlaces
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.PrincipalForms
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import MainProof.Data.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import MainProof.Data.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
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
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import MainProof.LowerBound.SpanningAuxiliaryForms.Parameters
public import MainProof.Data.ColumnLiftData
public import MainProof.Data.CompositeLift
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincareNorm

/-!
# Standard bounds for the projected Poincaré map

The class factor of the standard projected Poincaré map is positive.
The seesaw scale compares the lower chain with the composite upper lift.
-/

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
    (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ)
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
