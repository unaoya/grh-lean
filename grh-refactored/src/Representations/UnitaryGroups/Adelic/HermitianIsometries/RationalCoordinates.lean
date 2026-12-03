module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs

/-! # Rational coordinates in the frames of hermitian spaces -/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace UnitaryGroups.Space

open Matrix

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s)

/-- The rational points of V: the additive subgroup of 𝔸^n of the vectors x⁻¹y, y in E^n, where x is
the point `V.x` of V. -/
noncomputable def ratVectors : AddSubgroup (n → 𝔸 E) := V.vecAtPoint.toAddMonoidHom.range

variable {n' : Type*} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

/-- For a matrix i over E and spaces V, V' with adelic frames x, x', the adelic matrix x⁻¹ i x'. -/
def ratMap (V' : Space E n' s') (i : Matrix n n' E) : Matrix n n' (𝔸 E) :=
  V.x⁻¹.val * i.map (toAdele (E := E)) * V'.x.val

end UnitaryGroups.Space

end
