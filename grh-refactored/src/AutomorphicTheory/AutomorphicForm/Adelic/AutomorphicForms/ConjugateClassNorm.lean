module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix

/-!
# Conjugate norms of finite sums of automorphic values

A bound on the values in a finite linear combination gives a class-norm bound
with the exact sum of the conjugated coefficient norms.

## Relation to the literature

Source: undetermined.
-/

open NumberFields SchurModule UnitaryGroups

@[expose] public section


namespace AutomorphicForm

open Finset NumberField Real

/-- The class-count bound for the squared norm of a sum over the source classes with pointwise
bound `C`, measured over the target classes. -/
noncomputable def classSumNormSqBound {E X Y : Type} [Field E] [CMType E]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (K : Subgroup (Gf E X)) (J : Subgroup (Gf E Y)) (C : ℝ) : ℝ :=
  Nat.card (StdClasses J) * (Nat.card (StdClasses K) * C) ^ 2

/-- If the squared conjugate norm of each summand is at most `B`, the class sum
of the combination is at most the class count times `B` times the square of the
sum of the norms of the conjugated coefficients. -/
theorem classSum_weylNormSq_sum_smul_le {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {κ : InfinitePlace E → ℕ → ℕ}
    (K : Subgroup (Gf E n)) [IsLevel K] (σ : ℂ ≃+* ℂ)
    {T : Type} [Fintype T] (coeff : T → ℂ) (v : T → Gf E n → WeylIndex n κ → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t g, weylNormSq (σ ∘ v t g) ≤ B) :
    classSum stdRatPoints K (fun g ↦ weylNormSq (σ ∘ ∑ t, coeff t • v t g)) ≤
      Nat.card (StdClasses K) * (∑ t, ‖σ (coeff t)‖) ^ 2 * B := by
  have h_point (g : Gf E n) :
      √(weylNormSq (σ ∘ ∑ t, coeff t • v t g)) ≤ (∑ t, ‖σ (coeff t)‖) * √B := by
    calc
      _ ≤ ∑ t, √(weylNormSq (σ ∘ (coeff t • v t g))) :=
        sqrt_weylNormSq_sum_le σ univ _
      _ ≤ ∑ t, ‖σ (coeff t)‖ * √B := by
        refine sum_le_sum fun t _ ↦ ?_
        rw [weylNormSq_comp_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h t g)) (norm_nonneg _)
      _ = _ := by rw [sum_mul]
  calc
    _ ≤ Nat.card (StdClasses K) * ((∑ t, ‖σ (coeff t)‖) * √B) ^ 2 :=
      classSum_le_card_mul_sq h_point
    _ = _ := by rw [mul_pow, Real.sq_sqrt hB, ← mul_assoc]

end AutomorphicForm
