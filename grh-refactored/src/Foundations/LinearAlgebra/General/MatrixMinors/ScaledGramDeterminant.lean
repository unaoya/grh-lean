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

/-- Let `u : U →ₗ[ℂ] V` be a linear map between finite-dimensional complex inner product spaces `U`
and `V`, and `S` an endomorphism of `U` with `⟪u x, u y⟫ = a ⟪x, S y⟫` for all `x`, `y`. Then
`u.normDet ^ 2`, the volume det(u* u), equals `a ^ finrank ℂ U * S.det`.
The former name `normDet_sq_eq_pow_mul_det` described the formula for the determinant. -/
lemma normDet_sq_eq_pow_mul_det_of_inner_eq_smul {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : U →ₗ[ℂ] V) (S : End ℂ U) {a : ℂ}
    (h_gram : ∀ x y : U, inner ℂ (u x) (u y) = a * inner ℂ x (S y)) :
    u.normDet ^ 2 = a ^ finrank ℂ U * S.det := by
  -- The hypothesis says `u* u = a S`; take determinants, using `det (u* u) = normDet u ^ 2`.
  have h_adjoint_comp : u.adjoint ∘ₗ u = a • S :=
    ext fun y ↦ ext_inner_left ℂ fun x ↦ by
      simp only [comp_apply, adjoint_inner_right, LinearMap.smul_apply, inner_smul_right, h_gram]
  simpa [← normDet_sq] using congrArg LinearMap.det h_adjoint_comp

end MatrixAlgebra
