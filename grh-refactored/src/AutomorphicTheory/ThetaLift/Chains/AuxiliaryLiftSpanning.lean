module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ConjugateClassNorm
public import AutomorphicTheory.ThetaLift.Chains.CentralProjection
public import AutomorphicTheory.ThetaLift.Chains.PeriodLiftSpanning
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Spanning by forms with scaled integral lifts

A spanning family of principal forms with integral lifts stays spanning after
a scaled central projection. The conjugate norm bound retains the actual
class count and conjugate coefficient norm sum.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm Finset FormalSeries MatrixAlgebra NumberField NumberFields PadicHodge
  ProductFormula SchurModule
  UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

variable {E n H U T : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Group H] [AddCommGroup U] [Module ℂ U]
  {S : T → LevelPlaces E}
  {K : (θ : T) → Subgroup (∀ i : (S θ).ChosenIndex ⊕ (S θ).TwistIndex,
    GL n (ResField ((S θ).placeAt i)))}
  {χ : (θ : T) → K θ →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {L : (θ : T) → U →ₗ[ℂ] (S θ).LevelForm (K θ) (χ θ) κ e}
  {ρ : Representation ℂ H U} {ε : MonoidAlgebra ℂ H}
  {t : T → H → stdLevel E n}

/-- The scaled lifts are integral at the allowed places, and the lift at the
base twist satisfies the given bounds at every conjugation. -/
def HasAuxiliaryLiftBounds
    (L : (θ : T) → U →ₗ[ℂ] (S θ).LevelForm (K θ) (χ θ) κ e)
    (θ₀ : T) (γ : T → ℂ) (allowed : PrimePadicIso → T → Prop)
    (B : (ℂ ≃+* ℂ) → ℝ) (z : U) : Prop :=
  (∀ ι θ, allowed ι θ →
    γ θ • L θ z ∈ LevelPlaces.LevelForm.IntegralForm ι.place) ∧
  ∀ σ, (L θ₀ z).normSqAt σ ≤ B σ

/-- The class-sum cost of the central projection with coefficient
`Nat.card H * ε.coeff i` at a conjugation `σ`. -/
def scaledCentralProjectionClassFactor [Fintype H] (ε : MonoidAlgebra ℂ H)
    (level : Subgroup (Gf E n)) (σ : ℂ ≃+* ℂ) : ℝ :=
  Nat.card (StdClasses level) * (∑ i : H, ‖σ (Nat.card H * ε.coeff i)‖) ^ 2

/-- The norm after the projection is bounded by the projection's class-sum
cost times the pointwise squared norm bound on the original lift. -/
lemma normSqAt_lift_scaledCentralProjection_le [Fintype H] (θ : T)
    (h_translate : ∀ (i : H) (y : U) (g : Gf E n),
      L θ (ρ i y) g = L θ y (g * (t θ i : Gf E n)))
    (σ : ℂ ≃+* ℂ) {y : U} {B : ℝ}
    (hB : ∀ g, weylNormSq (σ ∘ L θ y g) ≤ B) :
    (L θ (scaledCentralProjection ρ ε y).val).normSqAt σ ≤
      scaledCentralProjectionClassFactor ε (levelOf (S θ).placeAt (K θ)) σ * B := by
  have h_nonneg : 0 ≤ B := (weylNormSq_nonneg _).trans (hB 1)
  unfold LevelPlaces.LevelForm.normSqAt scaledCentralProjectionClassFactor
  simp only [lift_scaledCentralProjection_apply h_translate]
  exact classSum_weylNormSq_sum_smul_le _ σ (fun i : H ↦ Nat.card H * ε.coeff i)
    (fun i g ↦ L θ y (g * (t θ i : Gf E n))) h_nonneg (fun _ g ↦ hB _)

/-- The scaled projection sends a spanning family of forms with integral
scaled lifts to a spanning family of the projection's range. A bound on the
projected lift at the base twist is carried along for each conjugation. -/
theorem span_auxiliaryLifts_scaledCentralProjection [Finite H] (θ₀ : T)
    (hε : IsCentralProj ε)
    (h_translate : ∀ (θ : T) (i : H) (y : U) (g : Gf E n),
      L θ (ρ i y) g = L θ y (g * (t θ i : Gf E n)))
    (γ : T → ℂ) (allowed : PrimePadicIso → T → Prop) (B : (ℂ ≃+* ℂ) → ℝ)
    {Y : Set U} (h_span : Submodule.span ℂ Y = ⊤)
    (h_int : ∀ y ∈ Y, ∀ ι θ, allowed ι θ →
      γ θ • L θ y ∈ LevelPlaces.LevelForm.IntegralForm ι.place)
    (h_size : ∀ y ∈ Y, ∀ σ, (L θ₀ (scaledCentralProjection ρ ε y).val).normSqAt σ ≤ B σ) :
    Submodule.span ℂ {z : LinearMap.range (ρ.asAlgebraHom ε) |
      HasAuxiliaryLiftBounds L θ₀ γ allowed B z.val} = ⊤ := by
  have h_onto : Submodule.map (scaledCentralProjection ρ ε) ⊤ = ⊤ := by
    rw [← LinearMap.range_eq_map]
    exact LinearMap.range_eq_top.2 (scaledCentralProjection_surjective ρ ε)
  rw [← h_span, ← Submodule.span_image] at h_onto
  refine eq_top_mono (Submodule.span_mono ?_) h_onto
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨fun ι θ h ↦ lift_scaledCentralProjection_mem_integralForm ι.place hε (h_translate θ)
    (h_int y hy ι θ h), h_size y hy⟩

/-- Applying the exact class-sum cost to a pointwise bound for the unprojected
lift gives a spanning family of auxiliary forms in the projected space. -/
theorem span_auxiliaryLifts_scaledCentralProjection_of_pointwise [Fintype H] (θ₀ : T)
    (hε : IsCentralProj ε)
    (h_translate : ∀ (θ : T) (i : H) (y : U) (g : Gf E n),
      L θ (ρ i y) g = L θ y (g * (t θ i : Gf E n)))
    (γ : T → ℂ) (allowed : PrimePadicIso → T → Prop) (B : (ℂ ≃+* ℂ) → ℝ)
    {Y : Set U} (h_span : Submodule.span ℂ Y = ⊤)
    (h_int : ∀ y ∈ Y, ∀ ι θ, allowed ι θ →
      γ θ • L θ y ∈ LevelPlaces.LevelForm.IntegralForm ι.place)
    (h_pointwise : ∀ y ∈ Y, ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ L θ₀ y g) ≤ B σ) :
    Submodule.span ℂ {z : LinearMap.range (ρ.asAlgebraHom ε) |
      HasAuxiliaryLiftBounds L θ₀ γ allowed
        (fun σ ↦ scaledCentralProjectionClassFactor ε (levelOf (S θ₀).placeAt (K θ₀)) σ * B σ)
        z.val} = ⊤ :=
  span_auxiliaryLifts_scaledCentralProjection θ₀ hε h_translate γ allowed _ h_span h_int
    (fun y hy σ ↦ normSqAt_lift_scaledCentralProjection_le θ₀ (h_translate θ₀) σ (h_pointwise y hy σ))

/-- Surjective grid restriction and the dual period formula give a spanning
family of auxiliary forms after the scaled central projection. The conjugate
squared norm bound keeps the projection class factor and the square of the
product of the hook number, the period denominator, and the period bound. -/
theorem span_auxiliaryLifts_of_gridRestriction [Fintype H]
    {Source : Type} [AddCommGroup Source] [Module ℂ Source]
    {κ' : InfinitePlace E → ℕ → ℕ} {e' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
    {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ}
    {r : Source →ₗ[ℂ] U} (h_r : Function.Surjective r)
    {Y : Set Source} (h_span : Submodule.span ℂ Y = ⊤)
    (θ₀ : T) {γ : T → ℂ} (hγ₀ : γ θ₀ = 1)
    (hA : IsDualPairing κ κ' e e' l A)
    {β : ℂ} {Ξ : T → Source → Gf E n → (WeylIndex n κ' → ℂ) → ℂ}
    (h_period : IsLiftPeriodPairing r L A γ β Ξ)
    {N : ℕ} {allowed : ℕ → T → Prop} {C : (ℂ ≃+* ℂ) → ℝ}
    (h_bounds : IsBoundedIntegralPeriodFamily θ₀ Y N C allowed Ξ)
    (hε : IsCentralProj ε)
    (h_translate : ∀ (θ : T) (i : H) (y : U) (g : Gf E n),
      L θ (ρ i y) g = L θ y (g * (t θ i : Gf E n))) :
    Submodule.span ℂ {z : LinearMap.range (ρ.asAlgebraHom ε) |
      HasAuxiliaryLiftBounds L θ₀ γ (fun ι θ ↦ allowed ι.prime θ)
        (fun σ ↦ scaledCentralProjectionClassFactor ε (levelOf (S θ₀).placeAt (K θ₀)) σ *
          ((hookNumber κ' (rankAt fun _ ↦ n) : ℝ) * N * C σ) ^ 2)
        z.val} = ⊤ := by
  have h_source := span_shortLifts_of_periodPairing (r := r) (L := L) (γ := γ) (β := β) (Ξ := Ξ) θ₀ hγ₀ hA h_period h_bounds h_r h_span
  exact span_auxiliaryLifts_scaledCentralProjection_of_pointwise θ₀ hε h_translate γ
    (fun ι θ ↦ allowed ι.prime θ) _ h_source
    (fun _ hy ι θ hθ ↦ hy.1 θ ι.prime ι.place hθ) (fun _ hy σ g ↦ hy.2 σ g)

end ThetaLift

end
