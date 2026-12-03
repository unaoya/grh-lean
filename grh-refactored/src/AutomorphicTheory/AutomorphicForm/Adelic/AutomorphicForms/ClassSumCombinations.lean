module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ConjugateClassNorm
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge

/-!
# Combinations of class sums

## Relation to the literature

Source: undetermined. Weighted class sums commute with evaluation of linear
maps, and the triangle inequality gives a bound for a sum of class sums.
-/

open NumberFields SchurModule UnitaryGroups

@[expose] public section

namespace AutomorphicForm

open Finset LinearMap NumberField Real

/-- Take a scaled sum of class sums of linear maps, with a separate level
subgroup for each summand. -/
noncomputable def scaledSumOfClassMaps {E n I X Y : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype I]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [Module ℚ Y] [IsScalarTower ℚ ℂ Y]
    (K : I → Subgroup (Gf E n)) (c : ℂ) (F : I → Gf E n → X →ₗ[ℂ] Y) : X →ₗ[ℂ] Y :=
  c • ∑ i, stdClassSum (K i) (F i)

/-- Applying the sum of maps gives the corresponding sum of class sums of values. -/
lemma scaledSumOfClassMaps_apply {E n I X Y : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype I]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [Module ℚ Y] [IsScalarTower ℚ ℂ Y]
    (K : I → Subgroup (Gf E n)) [∀ i, IsLevel (K i)]
    (c : ℂ) (F : I → Gf E n → X →ₗ[ℂ] Y) (x : X) :
    scaledSumOfClassMaps K c F x = c • ∑ i, stdClassSum (K i) fun g ↦ F i g x := by
  simp only [scaledSumOfClassMaps, LinearMap.smul_apply, LinearMap.sum_apply]
  refine congrArg (c • ·) (sum_congr rfl fun i _ ↦ ?_)
  exact map_classSum (LinearMap.applyₗ x) (F i)

/-- A uniform pointwise bound for a combination of inner class sums gives an
outer class-norm bound. The inner class counts and the number of summands enter
squared, and the outer class count enters linearly. -/
lemma classSum_weylNormSq_sum_classSum_le {E n m I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype I]
    {κ : InfinitePlace E → ℕ → ℕ} (K : Subgroup (Gf E n)) [IsLevel K]
    (J : I → Subgroup (Gf E m)) [∀ i, IsLevel (J i)] (σ : ℂ ≃+* ℂ)
    (v : I → Gf E m → Gf E n → WeylIndex n κ → ℂ) {C B : ℝ}
    (hB : 0 ≤ B) (h_classes : ∀ i, (Nat.card (StdClasses (J i)) : ℝ) ≤ C)
    (h_values : ∀ i h g, weylNormSq (σ ∘ v i h g) ≤ B) :
    classSum stdRatPoints K (fun g ↦ weylNormSq (σ ∘ ∑ i, stdClassSum (J i) (v i · g))) ≤
      Nat.card (StdClasses K) * ((Fintype.card I : ℝ) * C) ^ 2 * B := by
  let f (i : I) (g : Gf E n) := stdClassSum (J i) (v i · g)
  have h_term (i : I) (g : Gf E n) : weylNormSq (σ ∘ f i g) ≤ C ^ 2 * B := by
    have h_sqrt : √(weylNormSq (σ ∘ f i g)) ≤ C * √B :=
      (Rows.sqrt_weylNormSq_classSum_le σ fun h ↦ sqrt_le_sqrt (h_values i h g)).trans
        (mul_le_mul_of_nonneg_right (h_classes i) (sqrt_nonneg _))
    calc
      _ = √(weylNormSq (σ ∘ f i g)) ^ 2 := (sq_sqrt (weylNormSq_nonneg _)).symm
      _ ≤ (C * √B) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h_sqrt _
      _ = _ := by rw [mul_pow, sq_sqrt hB]
  simpa only [f, one_smul, map_one, norm_one, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_pow,
    mul_assoc] using classSum_weylNormSq_sum_smul_le K σ (fun _ : I ↦ 1) f
      (mul_nonneg (sq_nonneg C) hB) h_term

end AutomorphicForm
