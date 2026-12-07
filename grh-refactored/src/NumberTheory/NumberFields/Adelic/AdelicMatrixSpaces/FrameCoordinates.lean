module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions

/-! # Coordinates of a rational vector in a finite adelic frame -/

open MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

namespace NumberFields.Variety

open NumberField Matrix

variable {n : Type} [Fintype n] [DecidableEq n]
  {E : Type} [Field E] [NumberField E] (g : GL n (𝔸f E))

/-- The coordinates of a rational vector in the adelic frame `g`: the `E`-linear map `y ↦ g⁻¹ y`
from `Eⁿ` to `n`-tuples of finite adeles. -/
def frameCoords : (n → E) →ₗ[E] n → 𝔸f E :=
  g⁻¹.1.mulVecLin.restrictScalars E ∘ₗ (Algebra.linearMap E (𝔸f E)).compLeft n

end NumberFields.Variety

end
