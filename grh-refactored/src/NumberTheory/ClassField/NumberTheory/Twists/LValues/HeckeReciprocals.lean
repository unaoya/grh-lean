module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios

/-!
# Products of Hecke value reciprocals

## Relation to the literature

Source: undetermined.
-/

open NumberFields NumberField

@[expose] public section


namespace ClassField

/-- The product of the main-pair reciprocals and the inverses of the signed ramified ratios. -/
noncomputable def heckeReciprocalProd
    {E : Type} [Field E] [CMType E] {S : Set (FinPlace E)}
    {pointUpper levelModulus : ℕ} {weightUpper : ℝ} {I J : Type*}
    (mainIndices : Finset I) (ramifiedIndices : Finset J)
    (mainPair : I → CriticalPair E S pointUpper weightUpper)
    (ramifiedPair : J → CriticalPair E S pointUpper weightUpper)
    (sign : J → ℤˣ) (ϑ : Twist E levelModulus)
    (mainReciprocal : I → CriticalPair E S pointUpper weightUpper → Twist E levelModulus → ℂ) : ℂ :=
  (∏ a ∈ mainIndices, mainReciprocal a (mainPair a) ϑ) *
    ∏ b ∈ ramifiedIndices, ((ramifiedPair b).ratio ϑ.toTameChar (sign b))⁻¹

/-- The exponent of the norm of the twist modulus in the product of Hecke ratios for a
family of critical pairs. Each evaluation point contributes its square. -/
def twistModulusNormExponent
    {E : Type} [Field E] [CMType E] {S : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ} {I : Type*} [Fintype I]
    (pairs : I → CriticalPair E S pointUpper weightUpper) : ℕ :=
  ∑ i, (pairs i).z ^ 2

end ClassField
