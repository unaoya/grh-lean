module

public import NumberTheory.DirichletL.LegendrePrimeSum

/-!
# The weighted prime sum in each direction

The prime sum measures the guaranteed divisibility of a derivative in one direction.
The direction amount sums the derivative size less this divisibility over the infinite places.
-/

@[expose] public section


noncomputable section

namespace ClassField

variable {ι : Type*} [Mul ι]

/-- The weighted prime sum `s_fin(y, σ) = ∑ Λ_K(ν) (y / ν - κ(-ν σ))₊` over `1 ≤ ν ≤ a`.
The factor `Λ_K(ν) = Λ(ν) (1 - χ_K(ν))` is `LegendrePrimeSum.lambdaKResidueClass d 1 ν`. The place `-ν σ`
is the product of `placeOfInt (-ν)` and `σ`. The former name `primeSum` referred to this sum
indexed by prime powers. -/
def weightedPrimeSum (d : ℕ) [Fact d.Prime] (a : ℕ)
    (placeOfInt : ℤ → ι) (weight : ι → ℕ) (y : ℝ) (σ : ι) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 a, LegendrePrimeSum.lambdaKResidueClass d 1 ν * (y / ν - weight (placeOfInt (-ν) * σ))⁺

/-- The total `∑_σ (s_∞(κ(σ)) - s_fin(κ(σ), σ))` of the derivative size less the weighted prime
sum at each place. Here `s_∞ = jetSize` and `κ = weight`. -/
def directionAmount [Fintype ι] (d : ℕ) [Fact d.Prime] (a : ℕ)
    (placeOfInt : ℤ → ι) (weight : ι → ℕ) (jetSize : ℕ → ℝ) : ℝ :=
  ∑ σ : ι, (jetSize (weight σ) - weightedPrimeSum d a placeOfInt weight (weight σ) σ)

end ClassField

end
