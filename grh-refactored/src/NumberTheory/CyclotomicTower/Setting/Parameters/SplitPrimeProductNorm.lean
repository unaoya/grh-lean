module

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

@[expose] public section


open NumberField

namespace CyclotomicTower.Parameters

/-- The norm `a * star a = ∏ i, p i` is the product of distinct primes
`p i ≡ 1 mod (P.q₁ s * P.d)`, so each prime splits completely in `P.E s`. -/
structure IsSplitPrimeProductNorm (P : Parameters) (s : ℕ) {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (a : 𝓞 (P.E s)) : Prop where
  prime : ∀ i, (p i).Prime
  injective : Function.Injective p
  modEq_one : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d]
  mul_star : a * star a = ((∏ i, p i : ℕ) : 𝓞 (P.E s))

end CyclotomicTower.Parameters
