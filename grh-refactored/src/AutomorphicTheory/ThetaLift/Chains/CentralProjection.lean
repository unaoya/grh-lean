module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.General.Groups.CharacterTheory
public import NumberTheory.NumberFields.General.NumberTheory.IntegralElementsNorm

/-!
# Lifts of a scaled central projection

When a lift transports a finite group action to integral right translations,
multiplication by the group order makes the central projection preserve
integral lifts.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm Finset MatrixAlgebra NumberField NumberFields PadicHodge SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

variable {H U : Type} [Group H] [AddCommGroup U] [Module ℂ U]

/-- The action of a group algebra element, mapping to its range and scaled by
the order of the group to clear the character coefficients. -/
def scaledCentralProjection (ρ : Representation ℂ H U) (ε : MonoidAlgebra ℂ H) :
    U →ₗ[ℂ] LinearMap.range (ρ.asAlgebraHom ε) :=
  (Nat.card H : ℂ) • (ρ.asAlgebraHom ε).rangeRestrict

/-- Apply the scaled central projection after translation by a group element. -/
abbrev scaledCentralProjectionTranslate (ρ : Representation ℂ H U) (ε : MonoidAlgebra ℂ H)
    (s : H) : U →ₗ[ℂ] LinearMap.range (ρ.asAlgebraHom ε) :=
  (Nat.card H : ℂ) • ((ρ.asAlgebraHom ε).rangeRestrict ∘ₗ ρ s)

/-- Scaling by the order of the finite group preserves surjectivity onto the
range of the projection. -/
lemma scaledCentralProjection_surjective [Finite H] (ρ : Representation ℂ H U) (ε : MonoidAlgebra ℂ H) :
    Function.Surjective (scaledCentralProjection ρ ε) := by
  have h_card : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  apply LinearMap.range_eq_top.1
  rw [scaledCentralProjection, LinearMap.range_smul _ _ h_card, LinearMap.range_rangeRestrict]

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {S : LevelPlaces E}
  {K : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
  {χ : K →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {L : U →ₗ[ℂ] S.LevelForm K χ κ e} {ρ : Representation ℂ H U} {ε : MonoidAlgebra ℂ H}
  {rightTranslate : H → stdLevel E n}

/-- A lift that carries the finite group action to right translations sends the
scaled projection to the corresponding finite sum of translates. -/
lemma lift_scaledCentralProjection_apply [Fintype H]
    (h_translate : ∀ (t : H) (y : U) (g : Gf E n),
      L (ρ t y) g = L y (g * (rightTranslate t : Gf E n))) (y : U) (g : Gf E n) :
    L (scaledCentralProjection ρ ε y).val g =
      ∑ t : H, (Nat.card H * ε.coeff t) • L y (g * (rightTranslate t : Gf E n)) := by
  have h_value : (scaledCentralProjection ρ ε y).val = (Nat.card H : ℂ) • (ρ.asAlgebraHom ε) y := rfl
  calc
    _ = ∑ t : H, (Nat.card H * ε.coeff t) • AutomorphicForm.Rows.evalForm g (L (ρ t y)) := by
      rw [h_value, asAlgebraHom_eq_sum, AutomorphicForm.Rows.apply_eq_evalForm]
      simp [map_sum, map_smul, smul_sum, mul_smul]
    _ = _ := by simp only [← AutomorphicForm.Rows.apply_eq_evalForm, h_translate]

/-- The scaled central projection preserves integrality of the lifted form. -/
lemma lift_scaledCentralProjection_mem_integralForm [Finite H] {p : ℕ} [Fact p.Prime]
    (j : PadicPlace p) (hε : IsCentralProj ε)
    (h_translate : ∀ (t : H) (y : U) (g : Gf E n),
      L (ρ t y) g = L y (g * (rightTranslate t : Gf E n)))
    {y : U} {γ : ℂ} (h_integral : γ • L y ∈ LevelPlaces.LevelForm.IntegralForm j) :
    γ • L (scaledCentralProjection ρ ε y).val ∈ LevelPlaces.LevelForm.IntegralForm j := by
  let : Fintype H := Fintype.ofFinite H
  intro g
  have h_value : (γ • L (scaledCentralProjection ρ ε y).val).val.val g =
      ∑ t : H, (Nat.card H * ε.coeff t) • γ • L y (g * (rightTranslate t : Gf E n)) := by
    calc
      _ = γ • L (scaledCentralProjection ρ ε y).val g := rfl
      _ = _ := by
        rw [lift_scaledCentralProjection_apply h_translate, smul_sum]
        simp only [smul_comm γ]
  rw [h_value]
  refine weylGauge_sum_le _ zero_le_one fun t _ ↦ ?_
  have h_int : IsIntegral ℤ (Nat.card H * ε.coeff t) :=
    hε.isChar_card_mul_coeff.isIntegral t
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove
    (hk := stdLevel_le_localLevel (rightTranslate t).2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral _ h_int)).trans
    (h_integral _)

end ThetaLift

end
