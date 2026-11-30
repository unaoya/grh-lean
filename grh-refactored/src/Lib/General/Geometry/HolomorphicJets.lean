module

public import Lib.General.Geometry.LineBundles
public import Lib.General.Topology

/-!
# First-order jets of families of complex points

`New.IsJet` specifies a point over a trivial square-zero extension. The condition compares
evaluation on local functions with the differential of their pullback along the family.
-/

@[expose] public section

namespace New

open CategoryTheory AlgebraicGeometry MonoidalCategory PointFn

variable {X : Scheme} {P : Type} {M : Type _} [FinComplexSpace.{0} P]
  [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M] [IsCentralScalar ℂ M]
  (φ : P → (Spec ⟨ℂ⟩ ⟶ X)) (w₀ : P)

/-- τ is a jet of the family φ at w₀ for ℓ. Here τ : Spec(ℂ ⊕ M) → X is a point of X over the
trivial square-zero extension ℂ ⊕ M of ℂ by the ℂ-module M, and ℓ sends differentials on P to M. The
condition: τ lands in every open U that contains φ(w₀), and s(τ) = s(φ w₀) + ℓ(d(s ∘ φ) at w₀) for
every section s of the structure sheaf over U. -/
def IsJet (ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M) (τ : Spec ⟨TrivSqZeroExt ℂ M⟩ ⟶ X) : Prop :=
  ∀ (U : X.Opens) (s : Γ(X, U)), LandsIn (φ w₀) U → LandsIn τ U ∧
    PointFn.ofSection s ⟨TrivSqZeroExt ℂ M⟩ τ = .inl (PointFn.ofSection s ⟨ℂ⟩ (φ w₀)) +
      .inr (ℓ (fderiv ℂ (fun w : P ↦ PointFn.ofSection s ⟨ℂ⟩ (φ w)) w₀))

end New
