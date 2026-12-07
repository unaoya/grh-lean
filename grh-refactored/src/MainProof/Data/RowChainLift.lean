module

public import MainProof.Data.RowChain

public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import MainProof.Data.RowLiftData
public import MainProof.Data.Forms
public import MainProof.Data.PrimeLosses
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.TargetParameter
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.PrincipalForms
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import MainProof.Data.RowIndices
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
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
public import MainProof.Data.Parameters
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.Data.WeightParameters

/-!
# Row-chain theta lift

The iterated lift on the row-chain spaces.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Finset LinearMap Module

attribute [local instance low] Fintype.ofFinite

section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

variable {P : Parameters} (D : AdmissibleData P)

/-- The lower chain on principal forms, with its block-parabolic residue level and character. -/
abbrev lowerChainLevelLift (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] (D.levelPlaces ϑ).LevelForm
      (blockParabolicResidueLevel (D.levelPlaces ϑ).placeAt
        (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m))
      (blockParabolicResidueDetChar (D.levelPlaces ϑ).placeAt (blockNumber D.m) Fin.succ
        (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)))
      (branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
  ThetaLift.blockParabolicLevelLift (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t)
      (D.levelPlaces ϑ) D.m (D.principalRep (D.spaceY 0)) (D.lowerChain ϑ)
      (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
      (blockParabolicResidueDetChar (D.levelPlaces ϑ).placeAt
        (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m) Fin.succ
        (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)))
      (D.hasBlockParabolicLiftLaw_lowerChain ϑ)
      (fun g ↦ blockParabolicResidueDetChar_apply _ _ _ _ g)

/-- The lower chain `D.lowerChainLevelLift ϑ.toTameChar` restricted to
`D.TargetForm`. Its target is the space at `blockParabolicResidueLevel` with
character `blockParabolicResidueDetChar`, column counts
`branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap)`
and last entry `D.lastEntry D.m`. -/
abbrev Θ (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
    D.TargetForm →ₗ[ℂ] (D.levelPlaces ϑ.toTameChar).LevelForm
      (blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
        (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m))
      (blockParabolicResidueDetChar (D.levelPlaces ϑ.toTameChar).placeAt (blockNumber D.m) Fin.succ
        (fun x l ↦ chainTamePart ϑ.toTameChar l ((D.levelPlaces ϑ.toTameChar).placeAt x)))
      (branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
  D.lowerChainLevelLift ϑ.toTameChar ∘ₗ D.TargetForm.subtype

end

end AdmissibleData

end
