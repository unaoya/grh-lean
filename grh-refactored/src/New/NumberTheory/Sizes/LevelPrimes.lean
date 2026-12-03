module

public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.NumberTheory.Levels.LevelN.Size

/-! # Separation of the primes of levels M and N -/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : Data P)

/-- Neither a place `w` above the prime `D.N` nor its conjugate is a chosen place
(`New.Data.IsChosen`), as the chosen places lie above the smaller primes `D.levelPrime i`. -/
lemma not_isChosen_of_N_mem {P : Parameters} (D : Data P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by
  -- A chosen place has norm a prime `D.levelPrime i < D.N`; `w` and `star w` have norm `D.N`.
  have h_norm : w.q = D.N := P.q_eq_of_modEq_one D.N_modEq_one hw
  have h_not_chosen (u : FinPlace D.E) (hu : u.q = D.N) (h_chosen : D.IsChosen u) : False := by
    obtain ⟨i, -, h_above⟩ := D.isChosen_iff.1 h_chosen
    have h_lt : D.levelPrime i < D.N := Nat.cast_lt.1 (D.levelPrime_mem_Ioo i).2
    have h_eq : D.levelPrime i = D.N := by rw [← D.q_eq_levelPrime h_above, hu]
    exact h_lt.ne h_eq
  exact ⟨h_not_chosen w h_norm, h_not_chosen (star w) (by rw [q_star, h_norm])⟩

/-- The quotient `c / c̄` for `c = D.chosenIdele` has component `1` at every place above `D.N`. -/
lemma chosenRatio_apply_of_N_mem {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) :
    (divStar D.chosenIdele).val w = 1 := by
  obtain ⟨h_self, h_conj⟩ : ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := D.not_isChosen_of_N_mem hw
  simp [coe_divStar, idele_inv_apply_and_ne_zero, D.chosenIdele_apply_of_not_isChosen, h_self,
    h_conj]

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a unit at the places
above the prime `D.N`. -/
lemma v_piM_eq_one_of_N_mem {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) :
    Valued.v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) w) = 1 := by
  rw [← v_chosenIdele, D.chosenIdele_apply_of_not_isChosen (D.not_isChosen_of_N_mem hw).1, map_one]

end New.Data
