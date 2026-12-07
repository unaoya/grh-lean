module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.Defs

/-! # LevelPrimes -/

section LevelPrimes

@[expose] public section

open ThetaLift

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AdmissibleData

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : AdmissibleData P)

/-- The conjugate of a place over `N` is outside the chosen family. -/
lemma not_isChosen_star_of_level_mem {P : Parameters} (D : AdmissibleData P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ¬D.IsChosen (star w) :=
  (D.not_isChosen_of_N_mem hw).2

end AdmissibleData
end

end LevelPrimes
