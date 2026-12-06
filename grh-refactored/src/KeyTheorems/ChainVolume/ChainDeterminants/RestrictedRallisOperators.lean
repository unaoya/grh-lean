module

public import Foundations.LinearAlgebra.General.LinearAlgebra.EndomorphismSeries

/-! # Determinants and Gram forms of restricted Rallis operators -/

@[expose] public section




namespace LinearMap

open Module

/-- If the matrix coefficients of an endomorphism are limits of coefficients
from one algebra action, it restricts to every invariant subspace.
Formerly `AdmissibleData.rallisOnGood`. -/
noncomputable def restrictOfHasSumInner
    {A U I : Type*} [Semiring A] [Algebra ℂ A]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (ρ : A →ₐ[ℂ] End ℂ U) (terms : I → A) (R : End ℂ U) (F : Submodule ℂ U)
    (h_preserve : ∀ a y, y ∈ F → ρ a y ∈ F)
    (h_sum : ∀ x y, HasSum (fun i ↦ inner ℂ x (ρ (terms i) y)) (inner ℂ x (R y))) : End ℂ F :=
  R.restrict fun y hy ↦ by
    obtain ⟨a, ha, -⟩ := ρ.exists_eq_actions_of_hasSum_inner ρ terms R R h_sum h_sum
    rw [← ha]
    exact h_preserve a y hy

/-- The simultaneous limits of two actions have equal determinants on their
invariant subspaces if every element of the algebra has equal determinants
there. Formerly `AdmissibleData.det_rallisOnGood_eq`. -/
theorem det_restrictOfHasSumInner_eq
    {A U V I : Type*} [Semiring A] [Algebra ℂ A]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (ρ : A →ₐ[ℂ] End ℂ U) (σ : A →ₐ[ℂ] End ℂ V) (terms : I → A)
    (R : End ℂ U) (R' : End ℂ V) (F : Submodule ℂ U) (F' : Submodule ℂ V)
    (h_preserve : ∀ a y, y ∈ F → ρ a y ∈ F)
    (h_preserve' : ∀ a y, y ∈ F' → σ a y ∈ F')
    (h_sum : ∀ x y, HasSum (fun i ↦ inner ℂ x (ρ (terms i) y)) (inner ℂ x (R y)))
    (h_sum' : ∀ x y, HasSum (fun i ↦ inner ℂ x (σ (terms i) y)) (inner ℂ x (R' y)))
    (h_det : ∀ a, ((ρ a).restrict (h_preserve a)).det = ((σ a).restrict (h_preserve' a)).det) :
    (restrictOfHasSumInner ρ terms R F h_preserve h_sum).det =
      (restrictOfHasSumInner σ terms R' F' h_preserve' h_sum').det := by
  obtain ⟨a, ha, ha'⟩ := ρ.exists_eq_actions_of_hasSum_inner σ terms R R' h_sum h_sum'
  have h_left : restrictOfHasSumInner ρ terms R F h_preserve h_sum =
      (ρ a).restrict (h_preserve a) := by
    ext x : 2
    exact LinearMap.congr_fun ha.symm x
  have h_right : restrictOfHasSumInner σ terms R' F' h_preserve' h_sum' =
      (σ a).restrict (h_preserve' a) := by
    ext x : 2
    exact LinearMap.congr_fun ha'.symm x
  rw [h_left, h_right, h_det]

/-- A common series computes the Gram form of a restricted lift and identifies its
Rallis determinant with that on the reference subspace. Formerly
`AdmissibleData.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero`
proved these two properties separately for each stage. -/
theorem restrictOfHasSumInner_gram_and_det
    {A U V W I : Type*} [Semiring A] [Algebra ℂ A]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
    (ρ : A →ₐ[ℂ] End ℂ U) (σ : A →ₐ[ℂ] End ℂ V) (terms : I → A)
    (R : End ℂ U) (R' : End ℂ V) (F : Submodule ℂ U) (F' : Submodule ℂ V)
    (h_preserve : ∀ a y, y ∈ F → ρ a y ∈ F)
    (h_preserve' : ∀ a y, y ∈ F' → σ a y ∈ F')
    (h_sum : ∀ x y, HasSum (fun i ↦ inner ℂ x (ρ (terms i) y)) (inner ℂ x (R y)))
    (h_sum' : ∀ x y, HasSum (fun i ↦ inner ℂ x (σ (terms i) y)) (inner ℂ x (R' y)))
    (h_det : ∀ a, ((ρ a).restrict (h_preserve a)).det = ((σ a).restrict (h_preserve' a)).det)
    (u : V →ₗ[ℂ] W) {c : ℂ} (h_gram : u.adjoint ∘ₗ u = c • R') :
    let R₀ := restrictOfHasSumInner ρ terms R F h_preserve h_sum
    let R₁ := restrictOfHasSumInner σ terms R' F' h_preserve' h_sum'
    (∀ x y : F', inner ℂ (u x) (u y) = c * inner ℂ x (R₁ y)) ∧ R₁.det = R₀.det := by
  intro R₀ R₁
  refine ⟨fun x y ↦ ?_, (det_restrictOfHasSumInner_eq ρ σ terms R R' F F' h_preserve h_preserve'
    h_sum h_sum' h_det).symm⟩
  rw [← adjoint_inner_right, ← comp_apply, h_gram, smul_apply, inner_smul_right]
  rfl

end LinearMap
