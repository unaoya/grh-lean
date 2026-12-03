module

public import Representations.UnitaryGroups.Adelic.Unitary.StrongApproximation

/-!
# The finite Gram matrix of an adelic frame

The finite part of an adelic point carries the Hermitian form to the identity matrix.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups.Space

open Matrix RingHom

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} {V : Space E ι ε}

/-- The finite part x_f of the point of a space (J, x) satisfies x_fᴴ J x_f = 1 over the finite
adeles, to which J is mapped entrywise. This is the finite part of `V.gram_point`. -/
lemma gram_xFin : V.xFin.valᴴ * V.J.map ((↑) : E → 𝔸f E) * V.xFin.val = 1 := by
  -- `using!` identifies the map E → 𝔸_f with the finite component of `toAdele`.
  simpa [stdForm, -coe_snd] using!
    congr_arg (Matrix.map · (snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))) V.gram_point

end UnitaryGroups.Space

end
