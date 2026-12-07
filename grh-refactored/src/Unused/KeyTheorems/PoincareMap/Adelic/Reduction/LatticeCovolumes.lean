module

public import KeyTheorems.PoincareMap.Adelic.Reduction.LatticeCovolumes
public import Representations.UnitaryGroups.Adelic.Reduction.MinkowskiTheorems
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.AdelicTorsion
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm

section LatticeCovolumes

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace PoincareMap

section LatticeComplement

open Matrix Fintype AddSubgroup Submodule

variable {A : Type*} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [DecidableEq π] [Fintype σ] [DecidableEq σ]
  [DecidableEq τ] [Fintype ρ] {M D : Submodule R (τ → A)} {K K' : Submodule R (σ → A)}
  {H J : Matrix π π A} {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

/-- Let `J` be hermitian and invertible, and let `F` and `n` be left invertible, with the columns of
`F` orthogonal to those of `n` for `J` and as many columns in all as `J` has rows. Then a vector
orthogonal to the columns of `n` is a combination of the columns of `F`. -/
lemma exists_mulVec_eq_of_orthogonal [Fintype τ] [StarRing A] {J : GL π A} {F : Matrix π σ A}
    {n : Matrix π τ A} (h_herm : J.valᴴ = J.val) (hF : HasLeftInv F) (hn : HasLeftInv n)
    (hFn : Fᴴ * J.val * n = 0) (hπ : card π = card σ + card τ) {v : π → A}
    (hv : nᴴ *ᵥ J.val *ᵥ v = 0) :
    ∃ w : σ → A, F *ᵥ w = v := by
  obtain ⟨r, hrF⟩ := hF
  obtain ⟨l, hln⟩ := hn
  exact ⟨orthogonalCoordinates J r v, orthogonalCoordinates_spec h_herm hrF hln hFn hπ hv⟩

end LatticeComplement

end PoincareMap
end

end LatticeCovolumes
