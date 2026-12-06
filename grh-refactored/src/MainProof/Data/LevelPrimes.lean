module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.ChosenPlaces

/-! # Separation of the primes of levels M and N -/

@[expose] public section

open ThetaLift


open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AdmissibleData

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : AdmissibleData P)

/-- Neither a place `w` above the prime `D.N` nor its conjugate is a chosen place
(`AdmissibleData.IsChosen`), as the chosen places lie above the smaller primes `D.levelPrime i`. -/
lemma not_isChosen_of_N_mem {P : Parameters} (D : AdmissibleData P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by
  exact Parameters.not_mem_and_star_not_mem_of_mem_splitPrime (S := {u | D.IsChosen u})
    D.levelPrime (Parameters.modEq_one_of_q₂_sq D.N_modEq_one_q₂_sq) D.levelPrime_modEq_one
    (fun _ ↦ D.nat_lt_of_hasLogBound) (fun _ hu ↦ by
      obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
      exact ⟨i, hi⟩) hw

end AdmissibleData
