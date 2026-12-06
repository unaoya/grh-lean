module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains

/-!
# Summability of the local summands for prime sums

The local weights collect the positive partner exponents for each prime.
-/

@[expose] public section


namespace ThetaFunction

open Real Nat

open scoped Classical in
/-- Over the contributing partner exponents, the positive part of `y / p ^ e - κ(partner e * σ)`
is summable. It is bounded by the norm of the geometric summand `y / p ^ e`. -/
lemma summable_posPart_sub_weight {Φ : Type*} [Mul Φ] (d p : ℕ) [Fact d.Prime] [Fact p.Prime]
    (partner : ℕ → Φ) (weight : Φ → ℕ) (y : ℝ) (σ : Φ) :
    Summable fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then
      (y / p ^ e - weight (partner e * σ))⁺ else 0 := by
  refine (hasSum_div_pow_positivePartnerExponents d p y).summable.norm.of_norm_bounded
    fun e ↦ ?_
  split_ifs
  · rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
    exact sup_le ((sub_le_self _ (cast_nonneg _)).trans (le_norm_self _)) (norm_nonneg _)
  · simp

end ThetaFunction
