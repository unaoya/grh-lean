module

public import NumberTheory.NumberFields.General.Algebra.FittingIdealsAndLengths
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteForm
public import Foundations.LinearAlgebra.General.LinearAlgebra.RelativeLength
public import Foundations.LinearAlgebra.NumberTheory.General.DiscreteValuationRingLength

section FittingIdealsAndLengths

open MatrixAlgebra

@[expose] public section

noncomputable section

namespace NumberFields

open Matrix Module Submodule LinearMap Finsupp LinearEquiv IsDiscreteValuationRing Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

variable {R B S T Z}

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- Let O be a discrete valuation ring and aO^n ⊆ L ⊆ O^n, a ≠ 0. There are a square matrix M with
rows in L and a submodule S of (O/a)^n whose annihilator in O^n is exactly L, with the valuation of
det M at most the length of S.

It is a consequence of the theorem on elementary divisors. -/
lemma exists_matrix_addVal_det_le_length (L : Submodule O (n → O)) (ha : a ≠ 0)
    (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → QuotSpan a),
      -- (a) the rows of `M` lie in `L`
      (∀ i : n, M i ∈ L) ∧
      -- (b) `L` is the orthogonal of `S`
      (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0) ∧
      -- (c) the determinant bound
      addVal O (det M) ≤ length O S := by
  obtain ⟨b⟩ := nonempty_fittingCoordinates L ha h_smul
  exact ⟨fittingRows L b, fittingDual L a h_smul b, fittingRows_spec L ha h_smul b⟩

end NumberFields

end
end

end FittingIdealsAndLengths
