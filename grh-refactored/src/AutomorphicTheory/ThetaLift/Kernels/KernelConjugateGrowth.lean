module

public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs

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

end New.Kernel

end
