module

public import AutomorphicTheory.ThetaLift.Chains.AuxiliaryLiftSpanning

/-!
# Norm bounds for auxiliary lifts

An auxiliary lift bound remains valid when its conjugate norm allowance increases.
-/

open AutomorphicForm NumberFields ProductFormula UnitaryGroups

@[expose] public section

namespace ThetaLift

/-- Enlarging the norm allowance preserves the integral and norm bounds for a lift. -/
lemma HasAuxiliaryLiftBounds.mono_normBound
    {E n U T : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [AddCommGroup U] [Module ℂ U]
    {S : T → LevelPlaces E}
    {K : (θ : T) → Subgroup (∀ i : (S θ).ChosenIndex ⊕ (S θ).TwistIndex,
      GL n (ResField ((S θ).placeAt i)))}
    {χ : (θ : T) → K θ →* ℂ} {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {L : (θ : T) → U →ₗ[ℂ] (S θ).LevelForm (K θ) (χ θ) κ e}
    {θ₀ : T} {γ : T → ℂ} {allowed : PrimePadicIso → T → Prop}
    {B B' : (ℂ ≃+* ℂ) → ℝ} {z : U}
    (h : HasAuxiliaryLiftBounds L θ₀ γ allowed B z) (hle : ∀ σ, B σ ≤ B' σ) :
    HasAuxiliaryLiftBounds L θ₀ γ allowed B' z :=
  ⟨h.1, fun σ ↦ (h.2 σ).trans (hle σ)⟩

end ThetaLift
