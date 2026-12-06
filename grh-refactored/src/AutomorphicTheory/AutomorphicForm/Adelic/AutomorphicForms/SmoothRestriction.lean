module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms

/-!
# Restriction of smooth forms

Pulling back along a continuous homomorphism and applying a coefficient map gives a
linear map of smooth forms when the rational embeddings and the coefficient actions are compatible.

## Relation to the literature

Source: undetermined.
-/

open NumberFields

@[expose] public section


namespace AutomorphicForm

variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V] [TopologicalSpace G]
  [IsTopologicalGroup G]

namespace SmoothForm

variable {H Δ W : Type*} [Group H] [Group Δ] [AddCommGroup W] [Module ℂ W]
  [TopologicalSpace H] [IsTopologicalGroup H] {e : Γ →* G} {ρ : Representation ℂ Γ V}
  {e' : Δ →* H} {ρ' : Representation ℂ Δ W}

/-- Restrict a smooth form along a continuous group homomorphism `α : H →* G` and an
intertwining map `A` on coefficients. Its value at `h` is `A (f (α h))`. -/
def restrictAlong (α : H →* G) (β : Δ →* Γ) (A : V →ₗ[ℂ] W)
    (hα : Continuous α) (h_emb : ∀ δ, α (e' δ) = e (β δ))
    (hρ : ∀ δ v, A (ρ (β δ) v) = ρ' δ (A v)) :
    SmoothForm e ρ →ₗ[ℂ] SmoothForm e' ρ' :=
  ((A.compLeft H).comp (LinearMap.funLeft ℂ V α)).restrict fun ψ ⟨h_smooth, h_equiv⟩ ↦ by
    refine ⟨((rightStabilizer ψ).comap α).isOpen_mono (fun k hk h ↦ ?_)
      (h_smooth.preimage hα), fun δ h ↦ ?_⟩
    · simpa only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
        LinearMap.funLeft_apply, map_mul] using congrArg (fun v ↦ A v) (hk (α h))
    · simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
        LinearMap.funLeft_apply, map_mul, h_emb, h_equiv (β δ) (α h), hρ]

/-- Evaluating the restriction at `h` applies the coefficient map to the value at `α h`. -/
@[simp] lemma restrictAlong_apply (α : H →* G) (β : Δ →* Γ) (A : V →ₗ[ℂ] W)
    (hα : Continuous α) (h_emb : ∀ δ, α (e' δ) = e (β δ))
    (hρ : ∀ δ v, A (ρ (β δ) v) = ρ' δ (A v)) (f : SmoothForm e ρ) (h : H) :
    (restrictAlong α β A hα h_emb hρ f).val h = A (f.val (α h)) := rfl

end SmoothForm

end AutomorphicForm

end
