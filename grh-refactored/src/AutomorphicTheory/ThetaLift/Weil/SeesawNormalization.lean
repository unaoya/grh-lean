module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import AutomorphicTheory.ThetaLift.Weil.WeightedCutSums
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Normalization of a seesaw identity

A scalar common to all twists can be converted to a unit. The rescaled upper-chain tensors
have denominator one, and their translations can be taken in a prescribed support.

## Relation to the literature

Source: undetermined.
-/

open ThetaLift

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

/-- The two composites give a common seesaw scale when each twist has a
suitable chain datum and the two values differ by that scale. -/
def SeesawScaleOfComposites {Twist Translation Source Terminal : Type*} [SMul ℂ Terminal]
    (lower : Twist → Source → Terminal) (upper : Twist → (Translation →₀ ℂ) → Source → Terminal)
    (isChainDatum : Twist → (Translation →₀ ℂ) → Prop) (scale : ℂˣ) : Prop :=
  ∀ θ, ∃ Ψ, isChainDatum θ Ψ ∧ ∀ φ, lower θ φ = (scale : ℂ) • upper θ Ψ φ

/-- One complex unit works for every twist if each twist admits integral, invariant
coefficients realizing the equality of the two compositions. -/
def SeesawScale {Twist Translation Source LowerStart UpperEnd LowerEnd : Type*}
    [AddCommMonoid Source] [Module ℂ Source] [AddCommMonoid LowerStart] [Module ℂ LowerStart]
    [AddCommMonoid UpperEnd] [Module ℂ UpperEnd] [AddCommMonoid LowerEnd] [Module ℂ LowerEnd]
    (poincare : Source →ₗ[ℂ] LowerStart) (lower : Twist → LowerStart →ₗ[ℂ] LowerEnd)
    (upper : Twist → (Translation →₀ ℂ) → Source → UpperEnd)
    (restrict : UpperEnd →ₗ[ℂ] LowerEnd)
    (isChainDatum : Twist → (Translation →₀ ℂ) → Prop) (scale : ℂˣ) : Prop :=
  SeesawScaleOfComposites (fun ϑ φ ↦ lower ϑ (poincare φ))
    (fun ϑ Ψ φ ↦ restrict (upper ϑ Ψ φ)) isChainDatum scale

/-- Suppose the two compositions agree with a common scalar `a` when the upper chain uses
`tensor θ`. If each `tensor θ` is an admissible combination of `C • vac x` with denominator
`d ≠ 0`, normalizing by `u = normUnit (a * C / d)` yields denominator one and bound `d * B θ`.
A replacement preserving each vacuum up to a root of unity permits support in `A' θ`.
The resulting seesaw scale is `u⁻¹`. -/
theorem seesawScale_of_admissibleTensors
    {Twist Translation Source LowerStart UpperEnd LowerEnd Tensor : Type*}
    [AddCommMonoid Source] [Module ℂ Source] [AddCommMonoid LowerStart] [Module ℂ LowerStart]
    [AddCommMonoid UpperEnd] [Module ℂ UpperEnd] [AddCommMonoid LowerEnd] [Module ℂ LowerEnd]
    [AddCommGroup Tensor] [Module ℂ Tensor]
    {poincare : Source →ₗ[ℂ] LowerStart} {lower : Twist → LowerStart →ₗ[ℂ] LowerEnd}
    {upper : Twist → Source → Tensor →ₗ[ℂ] UpperEnd} {restrict : UpperEnd →ₗ[ℂ] LowerEnd}
    {vac : Translation → Tensor} {tensor : Twist → Tensor} {A A' : Twist → Set Translation}
    {n : Twist → ℕ} {bounded : Twist → Prop} {B : Twist → ℝ} {a C : ℂ} {d : ℕ} (hd : d ≠ 0)
    {invariant : Twist → Tensor → Prop} {datumOK : Twist → (Translation →₀ ℂ) → Prop}
    (hDatum : ∀ θ Ψ, IsAdmissibleCoeffs (A' θ) (n θ) 1 (bounded θ) (d * B θ) Ψ →
      invariant θ (Ψ.sum fun x c ↦ c • vac x) → datumOK θ Ψ)
    (hComb : ∀ θ, IsAdmissibleCombination (fun x ↦ C • vac x) (A θ) (n θ) d (bounded θ) (B θ)
      (tensor θ))
    (hSupport : ∀ θ x, x ∈ A θ →
      ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ y ∈ A' θ, vac x = ζ • vac y)
    (hInv : ∀ θ, invariant θ ((normUnit (a * C / d)).val • a • tensor θ))
    (hPeriod : ∀ θ φ, lower θ (poincare φ) = a • restrict (upper θ φ (tensor θ))) :
    SeesawScale poincare lower (fun θ Ψ φ ↦ upper θ φ (Ψ.sum fun x c ↦ c • vac x)) restrict
      datumOK (normUnit (a * C / d))⁻¹ := by
  intro θ
  obtain ⟨Ψ, hΨ, hEq⟩ := ((hComb θ).normUnit_smul a hd).of_eq_isOfFinOrder_smul (hSupport θ)
  refine ⟨Ψ, hDatum θ Ψ hΨ (hEq ▸ hInv θ), fun φ ↦ ?_⟩
  simpa only [← hEq, map_smul, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
    using hPeriod θ φ

/-- An identity of all terminal periods gives the identity of the forms. The linear
terminal map takes the weighted sum of the cut tensors to the weighted sum of their images. -/
theorem eq_smul_map_weightedCutSum_of_inner
    {Q : ℕ → Type*} {Tensor H : Type*} [AddCommGroup Tensor] [Module ℂ Tensor]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m k : ℕ} (hk : k ≤ m)
    (base : ∀ i, Q i) (points : ∀ i, i < m → Finset (Q i))
    (μ : ∀ i, i < m → Q i → ℕ) (values : (∀ i, Q i) → Tensor)
    (R : Tensor →ₗ[ℂ] H) {lower : H} {c : ℂ}
    (h : ∀ x : H, inner ℂ x lower =
      c * weightedCutSum base points μ k hk (fun q ↦ inner ℂ x (R (values q)))) :
    lower = c • R (weightedCutSum base points μ k hk values) := by
  apply ext_inner_left ℂ
  intro x
  let L := innerₛₗ ℂ x ∘ₗ R
  calc
    _ = c * weightedCutSum base points μ k hk (L ∘ values) := h x
    _ = c * L (weightedCutSum base points μ k hk values) := by rw [map_weightedCutSum]
    _ = _ := by simp [L, inner_smul_right]

end ThetaLift.Seesaw

end
