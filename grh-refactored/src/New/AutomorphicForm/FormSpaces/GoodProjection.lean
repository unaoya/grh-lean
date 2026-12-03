module

public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import Lib.Weil.Seesaw
public import New.YoungDiagram.Indices.RowIndices
public import New.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import Lib.GaloisRep.LocalGlobal.HeckeBaseChange
public import Lib.Weil.TameAndSplittingCharacters.TameModulus
public import New.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import Lib.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import New.NumberTheory.Levels.LevelN.MatrixReduction
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import New.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import New.AutomorphicForm.Spaces.GradedLattices
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters

/-!
# The good projection after translation

Translate a principal-level form on Y₀ and apply the good idempotent, with the order of the
chosen finite group as the normalizing factor.
-/

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The map `|𝖦| · e₀ ∘ ρ(s)` sends a form of principal level on `Y₀` to the image of
the idempotent `e₀`. Here `ρ` is the principal-level action of the chosen finite group `𝖦`. -/
abbrev goodProjTranslate (s : D.chosenGL) :
    ↥(D.PrincipalForm (D.spaceY 0)) →ₗ[ℂ]
      LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) :=
  (Nat.card D.chosenGL : ℂ) •
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep (D.spaceY 0) s

/-- The underlying principal-level form after translation and projection. -/
lemma coe_goodProjTranslate_apply (s : D.chosenGL)
    (z : D.PrincipalForm (D.spaceY 0)) :
    (D.goodProjTranslate s z).val = (Nat.card D.chosenGL : ℂ) •
      ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) (D.principalRep (D.spaceY 0) s z) :=
  rfl

end New.Data
