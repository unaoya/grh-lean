module

public import AutomorphicTheory.ThetaLift.DescentPair.ComparisonOperator
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import NumberTheory.ClassField.NumberTheory.Twists.TwistPowers

/-!
# Comparison families under rescaling and twist powers

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields Weil

@[expose] public section


open Exchange

namespace LinearMap

/-- `period.IsScaledAdjointPeriod u G c` means that `period` is injective and equals
`c • G.adjoint ∘ₗ u`. Here `u` lifts the source into the target and `G` glues the
period space into that target. -/
structure IsScaledAdjointPeriod {S U V : Type}
    [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (period : S →ₗ[ℂ] U) (u : S →ₗ[ℂ] V) (G : U →ₗ[ℂ] V) (c : ℂ) : Prop where
  /-- The periods separate the source vectors. -/
  injective : Function.Injective period
  /-- The period map is the scaled adjoint of gluing composed with the lift. -/
  adjoint_comp_eq : c • G.adjoint ∘ₗ u = period

end LinearMap

namespace ThetaLift.DescentPair

open LevelPlaces.LevelForm

section ComparisonFamily

open Module
open scoped ComplexOrder

/-- A comparison operator family relates lifted pairings to the pairing at a base
twist, is orthogonal to false lifts, and preserves integrality at the allowed primes.
Its archimedean norm at the base twist is bounded by the supplied logarithm. -/
structure IsComparisonOperatorFamily
    {E Row Col 𝒯 X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    (O : 𝒯 → DescentPair E Row Col) (lift : ∀ v, X →ₗ[ℂ] (O v).FormV)
    (operator : ∀ v, End ℂ (O v).FormV) (baseTwist : 𝒯) (value : 𝒯 → ℂ)
    (e₀ : ∀ v, MonoidAlgebra ℂ ((O v).ChosenGL Row))
    (logBound : ℝ) (allowed : 𝒯 → ℕ → Prop) : Prop where
  base_ne_zero : value baseTwist ≠ 0
  base_positive : ∀ x, x ≠ 0 → 0 < inner ℂ x
    ((O baseTwist).pullbackComparison (lift baseTwist) (operator baseTwist) x)
  pairing : ∀ v x y, inner ℂ (lift v x) (operator v (lift v y)) =
    value v / value baseTwist * inner ℂ x
      ((O baseTwist).pullbackComparison (lift baseTwist) (operator baseTwist) y)
  orthogonal : ∀ v (z : (lift v).range),
    (O v).IsOrthogonalToFalseLifts (e₀ v) (lift v).rangeᗮ (operator v z)
  normSqAt_le : ∀ (φ : (O baseTwist).FormV) (σ : ℂ ≃+* ℂ),
    (operator baseTwist φ).normSqAt σ ≤ Real.exp logBound ^ 2 * φ.normSqAt σ
  integral : ∀ v p [Fact p.Prime] (ι : PadicPlace p) (φ : (O v).FormV),
    allowed v p → φ ∈ IntegralForm ι → operator v φ ∈ IntegralForm ι

namespace IsComparisonOperatorFamily

variable {E Row Col 𝒯 X : Type} [Field E] [CMType E] [WeilData E]
  [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
  {O : 𝒯 → DescentPair E Row Col} {lift : ∀ v, X →ₗ[ℂ] (O v).FormV}
  {operator : ∀ v, End ℂ (O v).FormV} {baseTwist : 𝒯} {value : 𝒯 → ℂ}
  {e₀ : ∀ v, MonoidAlgebra ℂ ((O v).ChosenGL Row)}
  {logBound : ℝ} {allowed : 𝒯 → ℕ → Prop}

/-- Reindex a comparison family by a map sending the new base twist to the old one. -/
theorem reindex {S : Type} (f : S → 𝒯) (s₀ : S) (h_base : f s₀ = baseTwist)
    (h : IsComparisonOperatorFamily O lift operator baseTwist value e₀ logBound allowed) :
    IsComparisonOperatorFamily (O ∘ f) (fun s ↦ lift (f s)) (fun s ↦ operator (f s)) s₀
      (value ∘ f) (fun s ↦ e₀ (f s)) logBound (fun s p ↦ allowed (f s) p) := by
  subst baseTwist
  exact ⟨h.base_ne_zero, h.base_positive, fun s ↦ h.pairing (f s),
    fun s ↦ h.orthogonal (f s), h.normSqAt_le, fun s ↦ h.integral (f s)⟩

end IsComparisonOperatorFamily

end ComparisonFamily

end ThetaLift.DescentPair

namespace ThetaLift

/-- An injective period is the scaled adjoint of a lift when it has the same inner
products with every test vector. -/
theorem _root_.LinearMap.IsScaledAdjointPeriod.of_inner_eq
    {X U V : Type} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {period : X →ₗ[ℂ] U} {u : X →ₗ[ℂ] V} {G : U →ₗ[ℂ] V} {c : ℂ}
    (h_inj : Function.Injective period)
    (h_inner : ∀ x z, c * inner ℂ z (G.adjoint (u x)) = inner ℂ z (period x)) :
    period.IsScaledAdjointPeriod u G c := by
  refine ⟨h_inj, LinearMap.ext fun x ↦ ext_inner_left ℂ fun z ↦ ?_⟩
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right] using h_inner x z

/-- Inserting the identity isometry before gluing preserves a scaled adjoint period. -/
theorem _root_.LinearMap.IsScaledAdjointPeriod.comp_refl
    {X U V : Type} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {period : X →ₗ[ℂ] U} {u : X →ₗ[ℂ] V} {G : U →ₗ[ℂ] V} {c : ℂ}
    (h : period.IsScaledAdjointPeriod u G c) :
    period.IsScaledAdjointPeriod u (G ∘ₗ (LinearIsometryEquiv.refl ℂ U).toLinearMap) c := by
  have h_refl : (LinearIsometryEquiv.refl ℂ U).toLinearMap = LinearMap.id := rfl
  rw [h_refl, LinearMap.comp_id]
  exact h

open LevelPlaces.LevelForm in
/-- A comparison family satisfies any larger archimedean logarithmic bound. -/
theorem DescentPair.IsComparisonOperatorFamily.mono_logBound
    {E Row Col 𝒯 X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    {O : 𝒯 → DescentPair E Row Col} {lift : ∀ v, X →ₗ[ℂ] (O v).FormV}
    {operator : ∀ v, Module.End ℂ (O v).FormV} {baseTwist : 𝒯} {value : 𝒯 → ℂ}
    {e₀ : ∀ v, MonoidAlgebra ℂ ((O v).ChosenGL Row)} {allowed : 𝒯 → ℕ → Prop}
    {bound upper : ℝ} (h : DescentPair.IsComparisonOperatorFamily O lift operator baseTwist value e₀ bound allowed)
    (h_bound : bound ≤ upper) : DescentPair.IsComparisonOperatorFamily O lift operator baseTwist value e₀ upper allowed :=
  { h with
    normSqAt_le := fun φ σ ↦ (h.normSqAt_le φ σ).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 h_bound) 2) (normSqAt_nonneg φ σ)) }

/-- Transport a comparison family along a stage power, keeping the same coprimality
condition at the finite primes because the modulus norm is unchanged. -/
theorem DescentPair.IsComparisonOperatorFamily.powTwist
    {E r n X : Type} [Field E] [CMType E] [WeilData E] {level m : ℕ}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    {O : Twist E level → DescentPair E r n} {lift : ∀ v, X →ₗ[ℂ] (O v).FormV}
    {operator : ∀ v, Module.End ℂ (O v).FormV} {value : Twist E level → ℂ}
    {e₀ : ∀ v, MonoidAlgebra ℂ ((O v).ChosenGL r)} {bound : ℝ}
    (h : DescentPair.IsComparisonOperatorFamily O lift operator 1 value e₀ bound (fun v p ↦ p.Coprime v.normQ))
    (j : ↥(Set.Icc 1 m)) :
    DescentPair.IsComparisonOperatorFamily (fun w : MFoldTwist E level m ↦ O (w.powTwist j))
      (fun w ↦ lift (w.powTwist j)) (fun w ↦ operator (w.powTwist j)) 1
      (fun w ↦ value (w.powTwist j)) (fun w ↦ e₀ (w.powTwist j)) bound (fun w p ↦ p.Coprime w.normQ) := by
  have h_norm (w : MFoldTwist E level m) : (w.powTwist j).normQ = w.normQ := rfl
  simpa only [Function.comp_def, h_norm] using
    h.reindex (fun w : MFoldTwist E level m ↦ w.powTwist j) 1 (MFoldTwist.one_powTwist j)

end ThetaLift
