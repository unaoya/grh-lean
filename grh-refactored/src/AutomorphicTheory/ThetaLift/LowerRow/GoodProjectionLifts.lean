module

public import AutomorphicTheory.ThetaLift.Chains.CentralProjection

/-!
# Translated projections and the good lift

The coefficients of a central idempotent control the sum for the scaled lift of a translate.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

namespace MatrixAlgebra.IsCentralProj

open Finset MonoidAlgebra

/-- The sum of the conjugated coefficient norms of a central idempotent over a subset of the
finite group is at most the order of the group. -/
lemma sum_norm_map_coeff_le_card {G : Type*} [Group G] [Finite G] {e : ℂ[G]}
    (h : IsCentralProj e) (σ : ℂ ≃+* ℂ) (S : Finset G) :
    (∑ t ∈ S, ‖σ (e.coeff t)‖) ≤ Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  calc
    _ ≤ ∑ _t ∈ S, (1 : ℝ) := sum_le_sum fun t _ ↦ by
      simpa using (h.map σ).norm_coeff_le_one t
    _ = (S.card : ℝ) := by simp
    _ ≤ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast S.card_le_univ

end MatrixAlgebra.IsCentralProj

namespace ThetaLift

open NumberField

/-- When a lift intertwines a finite group action with right translation, its value on a scaled
projection of a translate is the coefficient-weighted sum of the translated values. -/
lemma lift_scaledCentralProjection_translate_apply
    {H U E n : Type} [Group H] [Fintype H] [AddCommGroup U] [Module ℂ U]
    [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {S : LevelPlaces E}
    {K : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
    {χ : K →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {L : U →ₗ[ℂ] S.LevelForm K χ κ e} {ρ : Representation ℂ H U} {ε : MonoidAlgebra ℂ H}
    {rightTranslate : H → stdLevel E n}
    (h_translate : ∀ (t : H) (y : U) (g : Gf E n),
      L (ρ t y) g = L y (g * (rightTranslate t : Gf E n))) (s : H) (y : U) (g : Gf E n) :
    L (scaledCentralProjection ρ ε (ρ s y)).val g =
      ∑ t : H, (Nat.card H * ε.coeff t) • L y (g * (rightTranslate (t * s) : Gf E n)) := by
  rw [lift_scaledCentralProjection_apply (ε := ε) h_translate (ρ s y) g]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg (fun w ↦ (Nat.card H * ε.coeff t) • w) ?_
  calc
    _ = L (ρ t (ρ s y)) g := (h_translate t (ρ s y) g).symm
    _ = L (ρ (t * s) y) g := by rw [map_mul, Module.End.mul_apply]
    _ = _ := h_translate (t * s) y g

end ThetaLift
