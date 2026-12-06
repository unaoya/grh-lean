module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios

/-!
# Normalized reciprocals of Hecke value products

## Relation to the literature

Source: undetermined.
-/

open NumberFields NumberField

@[expose] public section


namespace ClassField

/-- Square the product of the supplied main-pair reciprocals and of the reciprocals of the signed
ramified ratios, then divide by the specified power of the twist modulus norm. This is the
component-based form of `AdmissibleData.normalizedHeckeValueReciprocal`. -/
noncomputable def normalizedHeckeValueReciprocal
    {E : Type} [Field E] [CMType E] {S : Set (FinPlace E)}
    {pointUpper levelModulus : ℕ} {weightUpper : ℝ} {I J : Type*}
    (mainIndices : Finset I) (ramifiedIndices : Finset J)
    (mainPair : I → CriticalPair E S pointUpper weightUpper)
    (ramifiedPair : J → CriticalPair E S pointUpper weightUpper)
    (sign : J → ℤˣ) (ϑ : Twist E levelModulus) (modulusExponent : ℕ)
    (mainReciprocal : I → CriticalPair E S pointUpper weightUpper → Twist E levelModulus → ℂ) : ℂ :=
  ((ϑ.normQ : ℂ) ^ modulusExponent)⁻¹ *
    ((∏ a ∈ mainIndices, mainReciprocal a (mainPair a) ϑ) *
      ∏ b ∈ ramifiedIndices, ((ramifiedPair b).ratio ϑ.toTameChar (sign b))⁻¹) ^ 2

/-- The exponent of the norm of the twist modulus in the product of Hecke ratios for a
family of critical pairs. Each evaluation point contributes its square. -/
def twistModulusNormExponent
    {E : Type} [Field E] [CMType E] {S : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ} {I : Type*} [Fintype I]
    (pairs : I → CriticalPair E S pointUpper weightUpper) : ℕ :=
  ∑ i, (pairs i).z ^ 2

end ClassField
