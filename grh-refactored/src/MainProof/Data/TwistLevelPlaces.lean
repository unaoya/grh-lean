module

public import MainProof.Data.LiftCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelGenerator
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.ModulusQuotientValuation
public import AutomorphicTheory.AutomorphicForm.General.LocalCongruenceConjugation
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.RowIndices
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.Levels.TwistLevels
public import MainProof.Data.Defs

/-! # The chosen and twisting places of the admissible data -/

open AutomorphicForm ClassField CyclotomicTower NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Ideal Seesaw

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}



/-- The tame part of the character of lift `j` is trivial outside the level places. -/
lemma liftTamePart_eq_one_of_notMem_levelPlaces (hw : w ∉ (D.levelPlaces ϑ).places) :
    D.liftTamePart ϑ j w = 1 := by
  refine ThetaLift.liftTamePart_eq_one D.chiMLocal ϑ j (D.chiMLocal_eq_one_of_not_isChosen ?_)
    (fun h ↦ hw ⟨.inr ⟨w, h⟩, rfl⟩)
  intro h
  have hw' : w ∈ Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) := by
    simpa only [FinPlace.range_ofAbovePrimeDividing D.piM_mul_star, Set.mem_ofPred_eq] using h
  obtain ⟨x, rfl⟩ := hw'
  exact hw ⟨.inl x, rfl⟩


end AdmissibleData

end
