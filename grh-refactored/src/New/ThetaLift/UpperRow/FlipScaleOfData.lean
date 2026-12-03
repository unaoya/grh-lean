module

public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import AutomorphicTheory.ThetaLift.Chains.FlipScale

/-! # Finite scaling for the glued spaces of the admissible data -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Seesaw WeilData Weil

variable {P : Parameters} (D : Data P)

/-- Let `η = normNegOne` be the chosen unit of norm `-1`, `α` the idele of the Weil data and
`c = D.chosenIdele`. The idele `flipScale = η̄ ᾱ / α` times `a / ā`, for `a = D.ideleA = α / c̄`,
is `η̄` times `divStar D.chosenIdele`. -/
lemma flipScale_mul_divStar_ideleA :
    (flipScale D.E : 𝔸f D.E) * divStar D.ideleA =
      star (normNegOne (E := D.E) : 𝔸f D.E) * (divStar D.chosenIdele).val := by
  -- The factors `α` and `ᾱ` cancel.
  have h_units : star WeilData.α * WeilData.α⁻¹ * (D.ideleA * star D.ideleA⁻¹) =
      D.chosenIdele * star D.chosenIdele⁻¹ := by
    simp [ideleA, div_eq_mul_inv, star_mul', mul_comm, mul_left_comm]
  have h_adeles : (↑(star WeilData.α * WeilData.α⁻¹ : (𝔸f D.E)ˣ) : 𝔸f D.E) * divStar D.ideleA =
      (divStar D.chosenIdele).val := by
    rw [coe_divStar, ← Units.coe_star, ← Units.val_mul, ← Units.val_mul, h_units,
      Units.val_mul, Units.coe_star, coe_divStar]
  rw [coe_flipScale, mul_assoc, h_adeles]

end New.Data

end
