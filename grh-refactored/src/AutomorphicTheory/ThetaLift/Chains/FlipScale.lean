module

public import AutomorphicTheory.Weil.DualPair.Flip

/-! # Finite scaling under negation of a Hermitian form -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace ThetaLift.Seesaw
end ThetaLift.Seesaw

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw
open Weil.Seesaw

open WeilData Weil

variable {E : Type} [Field E] [CMType E] [WeilData E]

variable (E) in
/-- The finite idele by which negating the form of a space scales its point: the finite part of
the conjugate of `flipIdele` for `η = normNegOne`, a unit of `Ô E` with `η̄ η = -1`. -/
def flipScale : (𝔸f E)ˣ :=
  Units.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).toMonoidHom
    (star (flipIdele normNegOne 1))

/-- The idele `flipScale E` is the conjugate of `η = normNegOne` times `ᾱ α⁻¹`, where `α` is the
finite idele of the Weil data. -/
lemma coe_flipScale :
    (flipScale E : 𝔸f E) = star (normNegOne (E := E) : 𝔸f E) * ↑(star α * α⁻¹ : (𝔸f E)ˣ) := by
  simp [flipScale, val_flipIdele, mul_assoc]

end ThetaLift.Seesaw

end
