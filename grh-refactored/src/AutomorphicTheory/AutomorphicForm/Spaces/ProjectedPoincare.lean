module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Basic.Complex.Basic

/-!
# Projection of a scaled Poincaré map

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

noncomputable section

/-- Apply the Poincaré map to the source submodule with the inverse scale,
then apply a projected translate. -/
def _root_.AutomorphicForm.projectedPoincareMapAt
    {Source Ambient Target : Type*}
    [AddCommMonoid Source] [Module ℂ Source] [AddCommMonoid Ambient] [Module ℂ Ambient]
    [AddCommMonoid Target] [Module ℂ Target]
    (poincare : Source →ₗ[ℂ] Ambient) (project : Ambient →ₗ[ℂ] Target)
    (U : Submodule ℂ Source) (scale : ℂˣ) : U →ₗ[ℂ] Target :=
  (project ∘ₗ poincare) ∘ₗ ((scale⁻¹ : ℂˣ).val • U.subtype)

end
