module

public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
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

/-! # Chosen places of the level and triviality of the tame part -/

@[expose] public section

open New

/-- The tame part of a tame character `ϑ` is trivial at every chosen place
(`New.Data.IsChosen`). -/
lemma New.Data.TameChar.tamePart_eq_one_of_isChosen {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    {v : FinPlace D.E} (hv : D.IsChosen v) : ϑ.tamePart v = 1 := by
  refine ϑ.tamePart_eq_one v fun hQ ↦ ?_
  -- The places of the modulus `ϑ.Q` are not chosen.
  obtain ⟨-, h_not_chosen, -⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hQ)
  exact h_not_chosen hv

/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`. -/
lemma New.Data.isChosen_levelPlaces_chosenPlace {P : Parameters} (D : Data P) (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) := by
  obtain ⟨k, w, hw, -⟩ := i
  exact hw
