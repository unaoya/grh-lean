module

public import Foundations.LinearAlgebra.General.MatrixMinors.GramDeterminant

/-!
# Gram determinant of a scalar multiple of a pairing

## Relation to the literature

Source: known. The identity follows by taking the determinant of the adjoint
composed with the map and applying the determinant law for scalar multiplication.
-/

@[expose] public section

namespace MatrixAlgebra

open LinearMap Module

/-- Let `u : U →ₗ[𝕜] V` be a linear map between finite-dimensional inner product spaces `U`
and `V` over an `RCLike` field `𝕜`, and `S` an endomorphism of `U` with
`⟪u x, u y⟫ = a ⟪x, S y⟫` for all `x`, `y`. Then `u.normDet ^ 2`, the volume det(u* u),
equals `a ^ finrank 𝕜 U * S.det`.
The former name `normDet_sq_eq_pow_mul_det` described the formula for the determinant. -/
lemma normDet_sq_eq_pow_mul_det_of_inner_eq_smul {𝕜 U V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [Module.Finite 𝕜 U]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module.Finite 𝕜 V]
    (u : U →ₗ[𝕜] V) (S : End 𝕜 U) {a : 𝕜}
    (h_gram : ∀ x y : U, inner 𝕜 (u x) (u y) = a * inner 𝕜 x (S y)) :
    (u.normDet : 𝕜) ^ 2 = a ^ finrank 𝕜 U * S.det := by
  -- The hypothesis says `u* u = a S`; take determinants, using `det (u* u) = normDet u ^ 2`.
  have h_adjoint_comp : u.adjoint ∘ₗ u = a • S := by
    refine LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
    simp only [comp_apply, adjoint_inner_right, LinearMap.smul_apply, inner_smul_right, h_gram]
  rw [← RCLike.ofReal_pow, normDet_sq, h_adjoint_comp, LinearMap.det_smul]

end MatrixAlgebra
