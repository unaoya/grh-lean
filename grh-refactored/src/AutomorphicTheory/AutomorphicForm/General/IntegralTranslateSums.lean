module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds

/-!
# Integral level forms from weighted right translates

## Relation to the literature

Source: new.
-/

open NumberFields SchurModule UnitaryGroups

@[expose] public section


namespace AutomorphicForm.LevelPlaces

open Finset NumberField LevelForm

/-- If a level form is a weighted sum of integral right translates of an algebraic form,
the same integer power of `p` makes both forms integral. The weights have absolute value
at most one and the integer exponent is at most the negative gauge exponent. -/
theorem zpow_smul_mem_integralForm_of_sum_rightTranslations
    {E n T : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {S : LevelPlaces E}
    {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
    {χ : H →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] (j : PadicPlace p) {r : ℝ} {β : ℤ}
    {φ : AlgForm (E := E) n κ e} {f : S.LevelForm H χ κ e}
    (hφ : letI := j; GaugeLe 1 ((p : ℝ) ^ r) φ) (hβ : (β : ℝ) ≤ -r)
    (t : Finset T) (a : T → ℂ) (u : T → Gf E n)
    (h_coeff : ∀ s ∈ t, ‖j.ιₚ (a s)‖ ≤ 1)
    (h_shift : ∀ s ∈ t, u s ∈ integralAbove n p)
    (h_eval : ∀ g, f g = ∑ s ∈ t, a s • φ.val (g * u s)) :
    (p : ℂ) ^ (-β) • f ∈ IntegralForm j := by
  let : PadicPlace p := j
  let c : ℂ := (p : ℂ) ^ (-β)
  have h_integral : GaugeLe (p := p) 1 1 (c • φ) := hφ.zpow_neg_smul hβ
  intro g
  change weylGauge κ e g (c • f g) ≤ 1
  rw [h_eval, smul_sum]
  simp only [smul_comm c]
  refine weylGauge_sum_le _ zero_le_one fun s hs ↦ ?_
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove g (h_shift s hs)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (h_coeff s hs)).trans ?_
  change weylGauge κ e (g * u s) (c • φ.val (g * u s)) ≤ 1
  simpa only [mul_one, Submodule.coe_smul, Pi.smul_apply] using h_integral (g * u s)

end AutomorphicForm.LevelPlaces

end
