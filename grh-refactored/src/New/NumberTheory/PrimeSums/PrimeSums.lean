module

public import New.Setting.Data
public import NumberTheory.ClassField.NumberTheory.Zeros.PrimeError

/-!
# The weighted prime sum in each direction

The prime sum measures the guaranteed divisibility of a derivative in one direction.
The direction amount sums the derivative size less this divisibility over the infinite places.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The prime sum `s_fin(y, σ) = ∑ Λ_K(ν) (y / ν - κ(-ν σ))₊` over `1 ≤ ν ≤ a`. Here
`Λ_K(ν) = Λ(ν) (1 - χ_K(ν))` is `lambdaKResidueClass P.d 1 ν`, and `-ν σ` is the product of `σ` with
`D.placeOfInt (-ν)`, which is the identity place if `ν` is not prime to `q₁`. -/
def primeSum (y : ℝ) (σ : D.Φ) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 D.a, lambdaKResidueClass P.d 1 ν * (y / ν - D.weight (D.placeOfInt (-ν) * σ))⁺

/-- The direction amount `∑_σ (s_∞(κ(σ)) - s_fin(κ(σ), σ))`, summed over all infinite places `σ`:
the size `s_∞ = D.jetSize` of a derivative of order `κ(σ)`, less the prime sum `s_fin = D.primeSum`
that measures its guaranteed divisibility. -/
def directionAmount : ℝ := ∑ σ : D.Φ, (D.jetSize (D.weight σ) - D.primeSum (D.weight σ) σ)

end New.Data

end
