module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Rank-one expansion from a tight frame

## Relation to the literature

Source: undetermined. The expansion is obtained by applying a linear map to the
reconstruction identity of a tight frame at the adjoint image of a vector.
-/

@[expose] public section

namespace MatrixAlgebra

/-- Transport the frame reconstruction identity through a linear map `G`. Then
`A * κ` times the operator `G ∘ G.adjoint` is the sum of the rank-one operators
from the vectors `G (f i)`, with each coefficient multiplied by `A`. -/
lemma smul_comp_adjoint_apply_eq_sum_of_tightFrame {U V I : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [Fintype I]
    (G : U →ₗ[ℂ] V) (f : I → U) (A : ℕ) {κ : ℂ}
    (h_frame : ∀ x : U, ∑ i, inner ℂ (f i) x • f i = κ • x) (y : V) :
    (((A : ℂ) * κ) • (G ∘ₗ G.adjoint)) y =
      ∑ i, (A • inner ℂ (G (f i)) y) • G (f i) := by
  have h_sum : ∑ i, inner ℂ (G (f i)) y • G (f i) = κ • G (G.adjoint y) := by
    simp only [← LinearMap.adjoint_inner_right, ← map_smul, ← map_sum, h_frame]
  simp [LinearMap.smul_apply, mul_smul, nsmul_eq_mul, ← Finset.smul_sum, ← h_sum]

end MatrixAlgebra
