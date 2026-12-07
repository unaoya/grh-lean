module

public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.ThetaLift.Kernels.KernelConjugateGrowth

/-!
# Conjugate norm of a chain of theta lifts

Joint invariance writes the chain as a sum over adelic classes. Bounds on the jet maps
multiply along the chain, and the triangle inequality gives the sum of coefficient norms.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Finset NumberField Real

section LevelErrors

variable {E : Type} [Field E] [CMType E]
    {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (K : ∀ j, Subgroup (Gf E (n j))) [∀ j, IsLevel (K j)]

/-- The logarithm of the number of tuples of adelic level classes in the chain. -/
def chainLogClassCount (m : ℕ) : ℝ :=
  log (Fintype.card (∀ j : Fin m, StdClasses (K j)))

/-- Twice the sum of the logarithmic class count, coefficient cost and per-edge jet
exponents after removing half of each logarithmic row size. -/
def chainCombinationLogError (m : ℕ) (C : ℝ) (jet row : ℕ → ℝ) : ℝ :=
  2 * (chainLogClassCount K m + C + ∑ j ∈ range m, (jet j - row j / 2))

end LevelErrors

/-- For a fixed point of the terminal stage the bound is the class count, times the
coefficient norm sum, times the product of the kernel bounds, times the source bound. -/
def ChainConjugateNormBound {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {Translation : Type*}
    (σ : ℂ ≃+* ℂ) (classes m : ℕ) (Ψ : Translation →₀ ℂ) (c : ℕ → ℝ)
    (B : ℝ) (value : WeylIndex n κ → ℂ) : Prop :=
  √(weylNormSq (σ ∘ value)) ≤ (classes : ℝ) *
    ((∑ t ∈ Ψ.support, ‖σ (Ψ t)‖) * ((∏ j ∈ range m, c j) * B))

/-- At free levels, a jointly invariant combination is bounded by the product of the kernel
growth factors, the sum of the conjugated coefficient norms, and the number of classes. -/
theorem chainConjugateNormBound_of_jointInvariance {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : (j : ℕ) → Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    (kernels : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {Translation : Type*} {m : ℕ} {Ψ : Translation →₀ ℂ}
    {Φ : Translation → ∀ j, S j}
    (hInv : IsJointlyInvariant kernels m Ψ.support (fun t ↦ Ψ t • LinearMap.id) Φ)
    (hFree : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {σ : ℂ ≃+* ℂ} {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hGrowth : ∀ t ∈ Ψ.support, ∀ j < m, Φ t j ∈ (kernels j).conjGrowth σ (c j))
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    {B : ℝ} (hB : ∀ g, √(weylNormSq (σ ∘ φ.val g)) ≤ B) (g : ∀ j, Gf E (n j)) :
    ChainConjugateNormBound σ (Fintype.card (∀ j : Fin m, StdClasses (K j))) m Ψ c B
      (∑ t ∈ Ψ.support, Ψ t • (chain kernels (Φ t) m φ).val (g m)) := by
  have h_term (t : Translation) (ht : t ∈ Ψ.support) (p : ∀ j, Gf E (n j)) :
      √(weylNormSq (σ ∘ kernelProduct kernels (Φ t) φ p m)) ≤ (∏ j ∈ range m, c j) * B :=
    apply_kernelProduct_le_prod_mul kernels (fun _ _ v ↦ √(weylNormSq (σ ∘ v)))
      hc (hGrowth t ht) hB p
  have h_sum := hInv.sum_chain_eq_sum_kernelProduct kernels hFree hφ g
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h_sum
  unfold ChainConjugateNormBound
  rw [h_sum]
  calc
    _ ≤ ∑ a : ∀ j : Fin m, StdClasses (K j), ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ *
        √(weylNormSq (σ ∘ kernelProduct kernels (Φ t) φ (classPoints a g) m)) := by
      grw [sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]
      simp
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_left (h_term t ht (classPoints a g)) (norm_nonneg _)).trans_eq ?_
      simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- With coefficient norm sum at most `exp C`, convert the product bound for the
square root of the norm to its squared-norm exponential. The contribution of a
stage of size `exp (J j)` is `2 * J j`. -/
theorem ChainConjugateNormBound.weylNormSq_le_exp
    {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {Translation : Type*}
    {σ : ℂ ≃+* ℂ} {classes m : ℕ} {Ψ : Translation →₀ ℂ} {J : ℕ → ℝ}
    {B C : ℝ} {value : WeylIndex n κ → ℂ}
    (h : ChainConjugateNormBound σ classes m Ψ (fun j ↦ exp (J j)) (√(exp B)) value)
    (hpos : 0 < classes) (hcoeff : (∑ t ∈ Ψ.support, ‖σ (Ψ t)‖) ≤ exp C) :
    weylNormSq (σ ∘ value) ≤ exp (B + 2 * (log classes + C + ∑ j ∈ range m, J j)) := by
  have hroot : √(weylNormSq (σ ∘ value)) ≤
      exp (log classes) * (exp C * ((∏ j ∈ range m, exp (J j)) * √(exp B))) := by
    rw [exp_log (Nat.cast_pos.mpr hpos)]
    exact h.trans (by gcongr)
  calc
    _ = √(weylNormSq (σ ∘ value)) ^ 2 := (sq_sqrt (weylNormSq_nonneg _)).symm
    _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
    _ = _ := by
      simp only [← exp_sum, ← exp_half, ← exp_add, ← exp_nat_mul]
      congr 1
      ring

end ThetaLift
