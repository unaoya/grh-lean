module

public import AutomorphicTheory.ThetaLift.Chains.LiftChains

/-! # Restriction after a chain of paired theta lifts -/

open AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift

open scoped TensorProduct

/-- Apply a tensor of paired lift data and restrict the terminal form after
identifying its stage with the domain of the restriction. -/
noncomputable abbrev restrictPairedTensorLift
    {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {m stage : ℕ} (h_stage : 2 * m = stage)
    (restrict : AlgForm (n stage) κ (e stage) →ₗ[ℂ] W)
    (z : TensorChain (fun j ↦ S (2 * j) ⊗[ℂ] S (2 * j + 1)) m)
    (φ : AlgForm (n 0) κ (e 0)) : W :=
  restrict (LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(AlgForm (n j) κ (e j)))
    h_stage (pairedTensorLift k m φ z))

end ThetaLift
