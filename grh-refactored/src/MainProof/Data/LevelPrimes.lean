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

/-- The level prime is one modulo `q₂`. -/
lemma N_modEq_one_q₂ : D.N ≡ 1 [MOD P.q₂ D.towerExp] :=
  D.N_modEq_one_q₂_sq.of_dvd (dvd_pow_self _ (by decide))

/-- The level prime is one modulo the cyclotomic conductor. -/
lemma N_modEq_one_conductor : D.N ≡ 1 [MOD P.q₁ D.towerExp * P.d] :=
  D.N_modEq_one_q₂.of_dvd Parameters.q₁_mul_d_dvd_q₂

/-- Neither a place `w` above the prime `D.N` nor its conjugate is a chosen place
(`AdmissibleData.IsChosen`), as the chosen places lie above the smaller primes `D.levelPrime i`. -/
lemma not_isChosen_of_N_mem {P : Parameters} (D : AdmissibleData P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by
  exact Parameters.not_mem_and_star_not_mem_of_mem_splitPrime (S := {u | D.IsChosen u})
    D.levelPrime D.N_modEq_one_conductor D.levelPrime_modEq_one
    (fun _ ↦ D.nat_lt_of_hasLogBound) (fun _ hu ↦ by
      obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
      exact ⟨i, hi⟩) hw


/-- A place over `N` is outside the chosen family. -/
lemma not_isChosen_of_level_mem {P : Parameters} (D : AdmissibleData P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ¬D.IsChosen w :=
  (D.not_isChosen_of_N_mem hw).1

/-- The conjugate of a place over `N` is outside the chosen family. -/
lemma not_isChosen_star_of_level_mem {P : Parameters} (D : AdmissibleData P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ¬D.IsChosen (star w) :=
  (D.not_isChosen_of_N_mem hw).2

end AdmissibleData
