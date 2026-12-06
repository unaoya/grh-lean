module

public import NumberTheory.ClassField.Global.ArtinMap
public import NumberTheory.NumberFields.ClassField.Places.Ideles
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

/-! # Galois characters from the norm-one torus -/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


namespace CyclotomicTower

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {C : Type*} [CommMonoid C]

/-- The Galois character `χ` comes from the norm-one torus: `χ(Art x) = η(x / x̄)` for an idele
class character `η` of modulus `I` that is trivial on the local components at `S ∪ S̄`. Here `S`
and `I` are sets of finite places of `E`, `S ∪ S̄` is `Set.conjClosure S`, `x̄` is `star x` and
`Art` is the Artin map `ClassField.artinMap`. -/
structure IsFromU1 (S I : Set (FinPlace E)) (χ : Gal(Ω/E) →* C) where
  /-- `χ` is locally constant. -/
  isLocallyConstant : IsLocallyConstant χ
  /-- `χ(Art x) = η(x / x̄)` for a character `η` of the finite ideles that is trivial on `Eˣ` and on
  the ideles that are units off `S ∪ S̄` and `≡ 1` at the places of `I` off `S ∪ S̄`. -/
  exists_ideleChar : ∃ η : (𝔸f E)ˣ →* C,
    (∀ x : Eˣ, η (principalIdele x) = 1) ∧
    (∀ a ∈ idelesUnitOff (Set.conjClosure S),
      (∀ w ∈ I \ S.conjClosure, Valued.v ((ideleAt w a).val - 1) < 1) → η a = 1) ∧
    ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = η (x / star x)

end CyclotomicTower
