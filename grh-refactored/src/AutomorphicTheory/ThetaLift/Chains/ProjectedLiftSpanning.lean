module

public import AutomorphicTheory.ThetaLift.Chains.ProjectedChainNorm
public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-!
# Integral spanning forms with bounded projected lifts

The image of the central difference product at a free level is spanned by short
integral forms. A seesaw identity and the finite projection formula bound the
projected lifts of this spanning family over every complex conjugation.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields SchurModule ThetaFunction UnitaryGroups UnitaryGroups.Space Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Finset NumberField Real Submodule

/-- At a free source level, central differences of a short basis give integral
spanning forms. A seesaw identity with scale `scale` and an upper-chain pointwise
squared norm bound `exp (B + J)` transfer the bound to every projected lower lift.
The bound retains the exact squared coefficient norm sum for each conjugation. -/
theorem span_integral_with_bounded_projectedLifts_of_centralDifferences
    {E n₀ nₘ : Type} [Field E] [CMType E] [Fintype n₀] [DecidableEq n₀]
    [Nonempty n₀] [Fintype nₘ] [DecidableEq nₘ]
    {κ₀ κₘ : InfinitePlace E → ℕ → ℕ} {e₀ eₘ : InfinitePlace E → ℤ}
    {K₀ : Subgroup (Gf E n₀)} [IsLevel K₀] (Kₘ : Subgroup (Gf E nₘ)) [IsLevel Kₘ]
    {Place : Type*} (S : Finset Place) (z : Place → unitary (𝔸f E))
    (hIntegral : ∀ v ∈ S, scalarFin n₀ (z v) ∈ stdLevel E n₀)
    (hFree : ∀ g : Gf E n₀, classAut stdRatPoints K₀ g = ⊥)
    {d m : ℕ} [NeZero d] (hDifferent : ↑d ∈ differentIdeal ℤ (𝓞 E))
    (hBoxes : Fintype.card n₀ * Fintype.card (InfinitePlace E) +
      boxes κ₀ (Fintype.card n₀) ≤ m)
    {B J : ℝ} (hThreshold : 4 ^ #S * (shortBasisConst E n₀ d : ℝ) ^ (6 * m) ≤ exp B)
    (W : Submodule ℂ (levelSpace (algFormRep κ₀ e₀) K₀))
    (hW : W = (centralDifferenceProduct S z).range)
    {F : Type*} [AddCommMonoid F] [Module ℂ F] {T : Type} [Fintype T] {Shift : Type*}
    (poincare : W →ₗ[ℂ] F) (lower : F →ₗ[ℂ] AlgForm nₘ κₘ eₘ)
    (project : Shift → F → Gf E nₘ → WeylIndex nₘ κₘ → ℂ)
    (coeff : T → ℂ) (translate : Shift → T → Gf E nₘ → Gf E nₘ)
    (hProject : ∀ s u g, project s u g = ∑ t, coeff t • (lower u).val (translate s t g))
    (scale : ℂˣ) (upper : W → AlgForm nₘ κₘ eₘ)
    (hSeesaw : ∀ φ, lower (poincare φ) = (scale : ℂ) • upper φ)
    (hUpper : ∀ (φ : W) (σ : ℂ ≃+* ℂ),
      (∀ h, weylNormSq (σ ∘ φ.val.val.val h) ≤ exp B) →
      ∀ g, weylNormSq (σ ∘ (upper φ).val g) ≤ exp (B + J)) :
    span ℂ {φ : W | (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], GaugeLe 1 1 φ.val.val) ∧
      ∀ s (σ : ℂ ≃+* ℂ), classSum stdRatPoints Kₘ
        (fun g ↦ weylNormSq (σ ∘ project s ((scale⁻¹).val • poincare φ) g)) ≤
        Nat.card (StdClasses Kₘ) * (∑ t, ‖σ (coeff t)‖) ^ 2 * exp (B + J)} = ⊤ := by
  have hSpan : span ℂ {φ : W | IsIntegralAndWeylNormSqLe (exp B) φ.val.val} = ⊤ := by
    rw [hW]
    exact span_isShort_centralDifferenceProduct_range_eq_top S z hIntegral hFree hDifferent hBoxes hThreshold
  refine eq_top_mono (span_mono ?_) hSpan
  rintro φ ⟨hInt, hShort⟩
  refine ⟨hInt, fun s σ ↦ ?_⟩
  exact classSum_weylNormSq_projected_le_of_seesaw Kₘ σ lower (project s) coeff (translate s)
    (hProject s) (poincare φ) scale (hSeesaw φ) (exp_nonneg _) (hUpper φ σ (hShort σ))

end ThetaLift

end
