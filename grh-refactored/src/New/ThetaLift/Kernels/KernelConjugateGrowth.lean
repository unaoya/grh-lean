module

public import Lib.Weil.CompactLift.ThetaKernelDefs

/-!
# Conjugate norm bounds for theta kernels

A datum has growth factor `c` if every Weil translate induces a jet map of norm at most `c`
on the conjugated Weyl modules.
-/

@[expose] public section

namespace New.Kernel

open NumberField Matrix Real

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ}
  {e ea : InfinitePlace E → ℤ} {K : Subgroup (Gf E n)}
  {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- Data whose jet maps after all Weil translates multiply the conjugated Gram norm
by at most `c`. -/
def conjGrowth (k : Kernel n n' κ e ea K S) (σ : ℂ ≃+* ℂ) (c : ℝ) : Set S :=
  {Φ | ∀ (g : Gf E n) (h : Gf E n') (ξ : WeylIndex n κ → ℂ),
    √(weylNormSq (σ ∘ k.jetMap (k.ω (g, h) Φ) ξ)) ≤ c * √(weylNormSq (σ ∘ ξ))}

/-- Growth factors add when two kernel data are added. -/
lemma add_mem_conjGrowth (k : Kernel n n' κ e ea K S) {σ : ℂ ≃+* ℂ}
    {a b : ℝ} {Φ Ψ : S} (hΦ : Φ ∈ k.conjGrowth σ a) (hΨ : Ψ ∈ k.conjGrowth σ b) :
    Φ + Ψ ∈ k.conjGrowth σ (a + b) := by
  intro g h ξ
  simp only [map_add, LinearMap.add_apply]
  calc
    _ ≤ √(weylNormSq (σ ∘ k.jetMap (k.ω (g, h) Φ) ξ)) +
        √(weylNormSq (σ ∘ k.jetMap (k.ω (g, h) Ψ) ξ)) := by
      apply sqrt_weylNormSq_le_of_dual σ
      intro y hy
      rw [dotProduct_add, map_add]
      exact (norm_add_le _ _).trans (add_le_add (hy _) (hy _))
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (hΦ g h ξ) (hΨ g h ξ)

/-- Multiplying a datum by `z` multiplies its growth factor by the norm of `σ z`. -/
lemma smul_mem_conjGrowth (k : Kernel n n' κ e ea K S) {σ : ℂ ≃+* ℂ}
    {c : ℝ} {Φ : S} (hΦ : Φ ∈ k.conjGrowth σ c) (z : ℂ) :
    z • Φ ∈ k.conjGrowth σ (‖σ z‖ * c) := by
  intro g h ξ
  simp only [map_smul, LinearMap.smul_apply, weylNormSq_comp_smul,
    sqrt_mul (sq_nonneg ‖σ z‖), sqrt_sq (norm_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hΦ g h ξ) (norm_nonneg _)

end New.Kernel

end
