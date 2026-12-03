module

public import New.ThetaLift.UpperRow.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Kernels.KernelConjugateGrowth

/-!
# Conjugate norm of a chain of theta kernels

The joint invariance gives a sum over adelic classes and translation data. A bound for each
kernel's jet map then multiplies along the chain.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

open Real Finset

/-- The conjugated Gram norm of a chain combination is bounded by the class count times the sum
of conjugated coefficient norms, the product of the kernel growth factors, and the source bound. -/
lemma sqrt_weylNormSq_chainCombination_le {P : Parameters} {D : Data P}
    {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    {σ : ℂ ≃+* ℂ} {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (h_growth : ∀ t ∈ Ψ.support, ∀ j < D.m, Φ t j ∈ (D.liftKernel ϑ j).conjGrowth σ (c j))
    {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), √(weylNormSq (σ ∘ (φ : D.FormX 0).val g)) ≤ B)
    (g : Gf D.E (D.X D.m)) :
    √(weylNormSq (σ ∘ (chainCombination ϑ Ψ Φ D.m φ).val g)) ≤
      (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)) : ℝ) *
        ((∑ t ∈ Ψ.support, ‖σ (Ψ t)‖) * ((∏ j ∈ range D.m, c j) * B)) := by
  obtain ⟨points, rfl⟩ : ∃ points : ∀ j : ℕ, Gf D.E (D.X j), points D.m = g :=
    ⟨Pi.mulSingle D.m g, by simp⟩
  have h_term (t : D.Translations) (ht : t ∈ Ψ.support) (p : ∀ j : ℕ, Gf D.E (D.X j)) :
      √(weylNormSq (σ ∘ kernelProduct (D.liftKernel ϑ) (Φ t) φ.val p D.m)) ≤
        (∏ j ∈ range D.m, c j) * B :=
    apply_kernelProduct_le_prod_mul (D.liftKernel ϑ) (fun _ _ v ↦ √(weylNormSq (σ ∘ v)))
      hc (h_growth t ht) hB p
  rw [chainCombination_eq_sum h_inv]
  calc
    _ ≤ ∑ a : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ *
        √(weylNormSq (σ ∘ kernelProduct (D.liftKernel ϑ) (Φ t) φ.val (classPoints a points) D.m)) := by
      grw [sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]
      simp
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_left (h_term t ht (classPoints a points)) (norm_nonneg _)).trans_eq ?_
      simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end New.Data

end
