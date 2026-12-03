module

public import Representations.UnitaryGroups.Adelic.Unitary.GramMatrix

/-!
# Gram matrices at adelic points

Compare the Gram pairing of vectors in adelic coordinates with the adelic image of the
rational Gram pairing.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups.Space

open Matrix

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s)

/-- For matrices `A`, `B` over `E`, the Gram matrix of `x⁻¹ A` and `x⁻¹ B` for the standard form is
the adelic image of the Gram matrix `Aᴴ J B` of `V`; here `x` is the adelic frame of `V`. -/
lemma gram_at_point_eq_map {a b : Type*} (A : Matrix n a E) (B : Matrix n b E) :
    (V.x⁻¹.val * A.map toAdele)ᴴ * stdForm E s * (V.x⁻¹.val * B.map toAdele) =
      (Aᴴ * V.J * B).map toAdele := by
  simp [map_J, Matrix.mul_assoc]

end UnitaryGroups.Space

end
