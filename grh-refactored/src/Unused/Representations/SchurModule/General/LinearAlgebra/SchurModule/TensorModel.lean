module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import Foundations.LinearAlgebra.General.MatrixMinors.MinorProducts

section TensorModel

open Analysis FormalSeries MatrixAlgebra SchurModule

@[expose] public section

noncomputable section

open MvPolynomial Finset Matrix Fintype Function «GL»

namespace SchurModule

section Tensors

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

variable [Fintype Φ]

end Tensors

section Action

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ]

variable [DecidableEq Φ]

end Action

section Embedding

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)]

variable (R n κ) in
/-- The module `nablaFamily R n κ` of Borel semi-invariants is the span of the products of minors
`fillingPoly R T` over all column fillings `T`, the coordinates of the tensor of the variables. -/
lemma span_fillingPoly :
    Submodule.span R (Set.range fun T : ColumnFilling n κ ↦ fillingPoly R T) =
      nablaFamily R n κ := by
  apply le_antisymm
  · exact Submodule.span_le.2 <| Set.range_subset_iff.2 fun T ↦
      prod_tableauPoly_mem_nabla (T := fillingRows T)
  · rw [← range_nablaCombination, Fintype.range_linearCombination, Submodule.span_le,
      Set.range_subset_iff]
    intro i
    -- Substituting the identity matrices into a basis element, a product of minors with rows in
    -- any order, expands it in the products with increasing rows.
    have h_expand : nablaBasis R n κ i =
        ∑ T : ColumnFilling n κ, (∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
          ((1 : Matrix (n τ) (n τ) R).submatrix ((i τ).val h j) (fillingRows T τ h j)).det) •
            fillingPoly R T :=
      (rowSubst_one _).symm.trans (rowSubst_prod_tableauPoly (fun _ ↦ 1) fun τ : Φ ↦ (i τ).val)
    rw [h_expand]
    exact Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

end Embedding

end SchurModule
end
end

end TensorModel
