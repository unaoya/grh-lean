module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ConjugateClassNorm

/-!
# Norms of projected theta lifts

Normalize the lower lift by the seesaw unit. When the projected values are finite
linear combinations of translated lower values, their squared class norm is
bounded using the terminal upper-chain norm and the conjugated coefficients.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open NumberField

/-- If `lower z = scale • ψ`, the squared class norm of the projection of `scale⁻¹ • z`
is at most `B` times the class count and the square of the conjugated coefficient norm sum,
provided every value of `ψ` has squared conjugate norm at most `B`. -/
theorem classSum_weylNormSq_projected_le_of_seesaw
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {F : Type*} [AddCommMonoid F] [Module ℂ F] {T : Type} [Fintype T]
    (K : Subgroup (Gf E n)) [IsLevel K] (σ : ℂ ≃+* ℂ)
    (lower : F →ₗ[ℂ] AlgForm n κ e)
    (project : F → Gf E n → WeylIndex n κ → ℂ)
    (coeff : T → ℂ) (translate : T → Gf E n → Gf E n)
    (hProject : ∀ z g, project z g = ∑ t, coeff t • (lower z).val (translate t g))
    (z : F) (scale : ℂˣ) {ψ : AlgForm n κ e}
    (hSeesaw : lower z = (scale : ℂ) • ψ)
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ g, weylNormSq (σ ∘ ψ.val g) ≤ B) :
    classSum stdRatPoints K (fun g ↦ weylNormSq (σ ∘ project ((scale⁻¹).val • z) g)) ≤
      Nat.card (StdClasses K) * (∑ t, ‖σ (coeff t)‖) ^ 2 * B := by
  have hNormalized : lower ((scale⁻¹).val • z) = ψ := by
    rw [map_smul, hSeesaw, smul_smul, Units.inv_mul, one_smul]
  simp only [hProject, hNormalized]
  exact classSum_weylNormSq_sum_smul_le K σ coeff (fun t g ↦ ψ.val (translate t g)) hB
    fun _ g ↦ hNorm _

end ThetaLift

end
