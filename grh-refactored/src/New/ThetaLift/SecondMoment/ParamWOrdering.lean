module

public import New.NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces
public import New.NumberTheory.Fields.ChosenIdeles
public import New.YoungDiagram.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.RowLiftData
public import Lib.Weil.Seesaw
public import New.ThetaLift.AuxiliaryPair
public import New.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.LiftIndicesAndLabels
public import New.ThetaLift.LiftLawsModuloN
public import New.NumberTheory.Fields.SplitLevel.Residues
public import New.YoungDiagram.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.SourceForms
public import New.NumberTheory.Fields.SplitLevel.ScalarFinAtPlace
public import New.ThetaLift.ColumnLiftData
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import New.ThetaLift.LiftChains
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights
public import New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles
public import New.AutomorphicForm.Spaces.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import New.YoungDiagram.Parameters

/-!
# Order of the row parameter

The decreasing position of each Harish–Chandra parameter is its basis number.
-/

@[expose] public section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- At every infinite place `v`, the parameter `D.paramW v` decreases along the numbering
`D.basisNumber` of the basis of `Y₀`: exactly `D.basisNumber i` of its entries exceed the entry at
`i` (`decreasingPosition` is the number of larger entries). -/
lemma decreasingPosition_paramW (v : D.Φ) (i : D.RowIndex) :
    decreasingPosition (D.paramW v) i = D.basisNumber i :=
  D.card_filter_basisNumber (q := fun j : D.RowIndex ↦ D.paramW v i < D.paramW v j) 0
    (D.basisNumber i) (by simp [paramW_lt_iff]) (by simp)

end New.Data
