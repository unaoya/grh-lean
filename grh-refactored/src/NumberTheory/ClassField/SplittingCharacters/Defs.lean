module

public import NumberTheory.ClassField.HeckeCharacter.Basic

/-!
# Splitting characters on the ideles of a CM field

A splitting character `υ` satisfies `υ(x̄) = υ(x)⁻¹`. It equals the product of the
archimedean phases on ideles whose finite component is a unit.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace ClassField

open NumberField

variable (E : Type*) [Field E] [CMType E]

/-- A splitting character: a unitary Hecke character `υ` of `E` with `υ x̄ = (υ x)⁻¹` that equals
`∏ x_τ / |x_τ|` (over the infinite places) when the finite part of the idele `x` is a unit of
`Ô`, that is, when the finite parts of `x` and of `x⁻¹` both lie in `Ô`. -/
class SplittingChar where
  /-- The unitary Hecke character υ of E. -/
  υ : HeckeChar E
  /-- If the finite part of the idele x is a unit of Ô, then υ(x) = ∏ x_τ / |x_τ| over the infinite
  places τ, where x_τ = `(x : 𝔸 E).fst τ` is the component of x at τ. -/
  υ_unit (x : (𝔸 E)ˣ) :
      x.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units →
        υ.1 x = ∏ w : InfinitePlace E, (x : 𝔸 E).fst w / ‖(x : 𝔸 E).fst w‖
  /-- Complex conjugation inverts υ: υ(x̄) = υ(x)⁻¹. -/
  υ_star (x : (𝔸 E)ˣ) : υ.1 (star x) = (υ.1 x)⁻¹

end ClassField

end
