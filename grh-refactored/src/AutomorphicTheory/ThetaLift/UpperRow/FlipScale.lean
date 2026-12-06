module

public import AutomorphicTheory.ThetaLift.Chains.FlipScale

/-!
## Relation to the literature

Source: undetermined.

# Finite scaling under negation with an auxiliary idele
-/

open ClassField NumberFields Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

open WeilData Weil

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- Let `η = normNegOne` be the chosen unit of norm `-1` and `α` the idele of the Weil data.
Multiplying `flipScale = η̄ ᾱ / α` by `a / ā` for `a = α / c̄` gives `η̄ (c / c̄)`.
The name `flipScale_mul_divStar_ideleA` referred to the auxiliary idele `a`. -/
lemma flipScale_mul_divStar_div_star (c : (𝔸f E)ˣ) :
    (flipScale E : 𝔸f E) * (divStar (WeilData.α / star c)).val =
      star (UnitaryGroups.Weil.normNegOne (E := E) : 𝔸f E) * (divStar c).val := by
  let a := WeilData.α / star c
  have h_units : star WeilData.α * WeilData.α⁻¹ * (a * star a⁻¹) =
      c * star c⁻¹ := by
    simp [a, div_eq_mul_inv, star_mul', mul_comm, mul_left_comm]
  have h_adeles : (↑(star WeilData.α * WeilData.α⁻¹ : (𝔸f E)ˣ) : 𝔸f E) * (divStar a).val =
      (divStar c).val := by
    rw [coe_divStar, ← Units.coe_star, ← Units.val_mul, ← Units.val_mul, h_units,
      Units.val_mul, Units.coe_star, coe_divStar]
  rw [coe_flipScale, mul_assoc, h_adeles]

end ThetaLift.Seesaw

end
