module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.GLn.PeriodPairingBounds

/-!
# Spanning by lifts bounded through periods

The period identity on dual test vectors determines the integrality and
conjugate size of scaled lifts. The scaled restrictions of a spanning family
still span when the restriction is surjective.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm FormalSeries Matrix MatrixAlgebra NumberField NumberFields PadicHodge
  SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

variable {E n Source U T : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [AddCommGroup Source] [Module ℂ Source] [AddCommGroup U] [Module ℂ U]
  {S : T → LevelPlaces E}
  {K : (θ : T) → Subgroup (∀ i : (S θ).ChosenIndex ⊕ (S θ).TwistIndex,
    GL n (ResField ((S θ).placeAt i)))}
  {χ : (θ : T) → K θ →* ℂ}
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ}
  {L : (θ : T) → U →ₗ[ℂ] (S θ).LevelForm (K θ) (χ θ) κ e}
  {r : Source →ₗ[ℂ] U}
  {γ : T → ℂ} {β : ℂ}
  {Ξ : T → Source → Gf E n → (WeylIndex n κ' → ℂ) → ℂ}

/-- The evaluations of the scaled lifts against dual test vectors agree with
the periods up to a single constant. -/
def IsLiftPeriodPairing (r : Source →ₗ[ℂ] U)
    (L : (θ : T) → U →ₗ[ℂ] (S θ).LevelForm (K θ) (χ θ) κ e)
    (A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ)
    (γ : T → ℂ) (β : ℂ) (Ξ : T → Source → Gf E n → (WeylIndex n κ' → ℂ) → ℂ) : Prop :=
  ∀ θ φ g v, v ⬝ᵥ A.map (↑) *ᵥ ((γ θ • L θ (r φ)) g) = β * Ξ θ φ g v

/-- Bounds for a family of periods on the short forms. These concern the
periods' denominator and conjugate sizes at the two kinds of places. -/
structure IsBoundedIntegralPeriodFamily (θ₀ : T) (Y : Set Source) (N : ℕ)
    (C : (ℂ ≃+* ℂ) → ℝ) (allowed : ℕ → T → Prop)
    (Ξ : T → Source → Gf E n → (WeylIndex n κ' → ℂ) → ℂ) : Prop where
  /-- The integer used to clear periods is nonzero. -/
  denominator_ne_zero : N ≠ 0
  /-- The bound for the conjugated periods is nonnegative. -/
  normBound_nonneg : ∀ σ, 0 ≤ C σ
  /-- The denominator clears periods of the integral dual test vectors at the allowed places. -/
  mul_mem_embValRing : ∀ φ ∈ Y, ∀ θ (p : ℕ) [Fact p.Prime] (j : PadicPlace p), allowed p θ →
    ∀ g ∈ integralAbove n p, ∀ v : WeylIndex n κ' → ℤ,
      N * Ξ θ φ g (Int.cast ∘ v) ∈ embValRing (ι := j)
  /-- The conjugated periods at the base twist satisfy the bound for all dual test vectors. -/
  norm_le : ∀ φ ∈ Y, ∀ (σ : ℂ ≃+* ℂ) g v,
    ‖σ (Ξ θ₀ φ g v)‖ ≤ C σ * √(weylNormSq (σ ∘ v))

/-- When the restriction is surjective, clearing the periods of the short
generators gives a spanning family with integral scaled lifts and the exact
conjugate squared Weyl norm bound at the base twist. -/
theorem span_shortLifts_of_periodPairing (θ₀ : T)
    (hγ₀ : γ θ₀ = 1) (hA : IsDualPairing κ κ' e e' l A)
    (h_period : IsLiftPeriodPairing r L A γ β Ξ)
    {Y : Set Source} {N : ℕ} {allowed : ℕ → T → Prop} {C : (ℂ ≃+* ℂ) → ℝ}
    (h_bounds : IsBoundedIntegralPeriodFamily θ₀ Y N C allowed Ξ)
    (h_r : Function.Surjective r) (h_span : Submodule.span ℂ Y = ⊤) :
    Submodule.span ℂ {z : U |
      (∀ θ (p : ℕ) [Fact p.Prime] (j : PadicPlace p), allowed p θ →
        γ θ • L θ z ∈ LevelPlaces.LevelForm.IntegralForm j) ∧
      ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ L θ₀ z g) ≤
        ((hookNumber κ' (rankAt fun _ ↦ n) : ℝ) * N * C σ) ^ 2} = ⊤ := by
  let s := periodPairingScale (hookNumber κ' (rankAt fun _ ↦ n)) N β
  have hs_ne : s ≠ 0 := periodPairingScale_ne_zero hookNumber_ne_zero h_bounds.denominator_ne_zero β
  refine eq_top_mono ?_ (LinearMap.range_eq_top.2 h_r)
  rw [r.range_eq_map, ← h_span, Submodule.map_span_le]
  intro φ hφ
  refine (Submodule.smul_mem_iff _ hs_ne).1 (Submodule.subset_span ⟨?_, ?_⟩)
  · intro θ p _ j hθ
    let : PadicPlace p := j
    rw [map_smul, smul_comm (γ θ) s]
    refine weylGauge_le_one_of_integralAbove _ fun g hg i ↦ ?_
    exact hA.mem_subring_smul_of_period_pairing embValRing.toSubring N β (h_period θ φ g)
      (h_bounds.mul_mem_embValRing φ hφ θ p j hθ g hg) i
  · intro σ g
    have h := hA.weylNormSq_smul_le_of_period_pairing σ N β (h_bounds.normBound_nonneg σ)
      (h_period θ₀ φ g) (h_bounds.norm_le φ hφ σ g)
    simpa only [hγ₀, one_smul, map_smul, s, AutomorphicForm.Rows.apply_eq_evalForm] using h

end ThetaLift

end
