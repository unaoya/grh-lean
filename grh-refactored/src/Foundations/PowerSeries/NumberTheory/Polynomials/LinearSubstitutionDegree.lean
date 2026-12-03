module

public import Foundations.LinearAlgebra.Base

/-!
# Total degree under a linear substitution
-/

open MatrixAlgebra

@[expose] public section

namespace FormalSeries

open MvPolynomial

/-- A substitution that sends each variable to a homogeneous linear polynomial can only
decrease total degree. -/
lemma totalDegree_apply_le_of_isHomogeneous_X {σ τ R : Type*} [CommRing R]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (h_linear : ∀ x : σ, (φ (X x)).IsHomogeneous 1)
    (f : MvPolynomial σ R) : (φ f).totalDegree ≤ f.totalDegree := by
  have h_term (α : σ →₀ ℕ) :
      (φ (monomial α (f.coeff α))).IsHomogeneous (1 * α.degree) := by
    rw [aeval_unique φ]
    exact (isHomogeneous_monomial _ rfl).aeval _ h_linear
  conv_lhs => rw [f.as_sum, map_sum]
  exact totalDegree_finsetSum_le fun α hα ↦
    (h_term α).totalDegree_le.trans ((one_mul _).trans_le (le_totalDegree hα))

end FormalSeries

end
