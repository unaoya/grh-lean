module

public import Foundations.LinearAlgebra.Base

/-! # Infinite-place embeddings and elementary instances for number fields -/

open MatrixAlgebra

@[expose] public section

namespace NumberFields.Variety

open NumberField

variable (E n : Type) [Field E]

/-- The space `(E ⊗ ℝ)ⁿ`, written as `n`-tuples of elements of the product of copies of `ℂ` over
the infinite places of `E`. -/
abbrev RealVectors : Type := n → InfinitePlace E → ℂ

end NumberFields.Variety

noncomputable section

namespace NumberFields

open NumberField

variable (E : Type*) [Field E] [NumberField E]

/-- The number 2^{r₂}/√|disc E|, where r₂ is the number of complex places of E. When E is totally
complex and the infinite places carry Lebesgue measure, it is the volume of the integral finite
adeles for which the quotient of the adeles by E has total mass one. -/
def volÔ : NNReal := 2 ^ InfinitePlace.nrComplexPlaces E / ‖NumberField.discr E‖₊.sqrt

variable {E} in
@[simp]
lemma volÔ_ne_zero : volÔ E ≠ 0 := by simp [volÔ, discr_ne_zero]

end NumberFields

end

namespace NumberFields

open NumberField

variable (E : Type*) [Field E] {n : Type*} (s : n → ℤˣ)

/-- The sign function on pairs (infinite place, coordinate) that returns the sign of the
coordinate, ignoring the place. -/
abbrev realSigns : InfinitePlace E × n → ℤˣ := fun p ↦ s p.2

end NumberFields

noncomputable section

namespace NumberFields

open NumberField

variable (E : Type*) [Field E]

/-- A choice, for each infinite place w of E, of a complex embedding Φ w of E that induces w. -/
class PlaceEmbedding where
  /-- For each infinite place w, a complex embedding of E. -/
  Φ : InfinitePlace E → E →+* ℂ
  /-- The embedding Φ w induces the place w. -/
  mk_Φ (w : InfinitePlace E) : InfinitePlace.mk (Φ w) = w

export NumberFields.PlaceEmbedding (Φ mk_Φ)

attribute [simp] mk_Φ

instance (priority := low) : PlaceEmbedding E where
  Φ := InfinitePlace.embedding
  mk_Φ := InfinitePlace.mk_embedding

/-- A CM number field E together with a choice, for each infinite place w of E, of a complex
embedding of E that induces w.
So `[CMType E]` includes the hypothesis that E is a CM number field. -/
class CMType extends NumberField E, IsCMField E, PlaceEmbedding E

variable [NumberField E]

/-- A number field is integral over `ℚ`. The instance `Star E` on a CM field needs this fact, and
instance search is too slow to find it. -/
instance isIntegral_rat : Algebra.IsIntegral ℚ E := .of_finite ℚ E

instance : DecidableEq (InfinitePlace E) := Classical.decEq _

section CMConjugation

open IsCMField

variable {E} [IsCMField E]

instance instStarRingRingOfIntegers_lib : StarRing (𝓞 E) where
  star := ringOfIntegersComplexConj E
  star_involutive := by aesop_cat
  star_mul := by grind
  star_add := by grind

@[simp, norm_cast] lemma coe_star_ringOfIntegers (x : 𝓞 E) : star x = star x.val := rfl

/-- A complex embedding φ of a CM field E commutes with complex conjugation: φ (x̄) is the complex
conjugate of φ x. -/
@[simp] lemma map_star_complex (φ : E →+* ℂ) (x : E) : φ (star x) = star (φ x) :=
  complexEmbedding_complexConj ..

end CMConjugation

end NumberFields

end

namespace NumberFields

open NumberField IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable (E) in
/-- The CM field `E` contains a primitive root of unity of order `7! = 5040`. Then the integers of
`E` contain an element `i` with `i² = -1` and `ī = -i`
(`NumberFields.HasPrimitiveRoot5040.fourthRoot_spec`), and an element `ω` with `ω + ω̄ = 1` and
`ω ω̄ = 2` (`NumberFields.HasPrimitiveRoot5040.quadraticPeriod_spec`).
So `y = i ω` has `y - ȳ = i`, a unit
(`NumberFields.HasPrimitiveRoot5040.skewUnitGenerator_spec`), and `E` is unramified at the finite places
over its maximal real subfield `E⁺`. In the comments such a field `E` is called stably unramified.
A place over `2` divides exactly one of `ω`, `ω̄`, so it is not fixed by conjugation. -/
class HasPrimitiveRoot5040 [IsCMField E] : Prop where
  /-- `E` contains a primitive root of unity of order `7! = 5040`. -/
  exists_primitive_root : ∃ ζ : E, IsPrimitiveRoot ζ 5040

end NumberFields
