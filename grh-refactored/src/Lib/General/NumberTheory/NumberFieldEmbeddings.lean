module

public import Lib.Base

/-! # Infinite-place embeddings and elementary instances for number fields -/

@[expose] public section

namespace New.Variety

open NumberField

variable (E n : Type) [Field E]

/-- The space `(E ⊗ ℝ)ⁿ`, written as `n`-tuples of elements of the product of copies of `ℂ` over
the infinite places of `E`. -/
abbrev RealVectors : Type := n → InfinitePlace E → ℂ

end New.Variety

noncomputable section

namespace New

open NumberField

variable (E : Type*) [Field E] [NumberField E]

/-- The number 2^{r₂}/√|disc E|, where r₂ is the number of complex places of E. When E is totally
complex and the infinite places carry Lebesgue measure, it is the volume of the integral finite
adeles for which the quotient of the adeles by E has total mass one. -/
def volÔ : NNReal := 2 ^ InfinitePlace.nrComplexPlaces E / ‖NumberField.discr E‖₊.sqrt

end New

end

namespace New

open NumberField

variable (E : Type*) [Field E] {n : Type*} (s : n → ℤˣ)

/-- The sign function on pairs (infinite place, coordinate) that returns the sign of the
coordinate, ignoring the place. -/
abbrev realSigns : InfinitePlace E × n → ℤˣ := fun p ↦ s p.2

end New

noncomputable section

namespace New

open NumberField

variable (E : Type*) [Field E]

/-- A choice, for each infinite place w of E, of a complex embedding Φ w of E that induces w. -/
class PlaceEmbedding where
  /-- For each infinite place w, a complex embedding of E. -/
  Φ : InfinitePlace E → E →+* ℂ
  /-- The embedding Φ w induces the place w. -/
  mk_Φ (w : InfinitePlace E) : InfinitePlace.mk (Φ w) = w

export PlaceEmbedding (Φ mk_Φ)

attribute [simp] mk_Φ

instance (priority := low) : PlaceEmbedding E where
  Φ := InfinitePlace.embedding
  mk_Φ := InfinitePlace.mk_embedding

variable [NumberField E]

/-- A number field is integral over `ℚ`. The instance `Star E` on a CM field needs this fact, and
instance search is too slow to find it. -/
instance isIntegral_rat : Algebra.IsIntegral ℚ E := .of_finite ℚ E

instance : DecidableEq (InfinitePlace E) := Classical.decEq _

end New

end

namespace New

open NumberField IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable (E) in
/-- The CM field `E` contains a primitive root of unity of order `7! = 5040`. Then the integers of
`E` contain an element `i` with `i² = -1` and `ī = -i`
(`New.HasPrimitiveRoot5040.fourthRoot_spec`), and an element `ω` with `ω + ω̄ = 1` and
`ω ω̄ = 2` (`New.HasPrimitiveRoot5040.quadraticPeriod_spec`).
So `y = i ω` has `y - ȳ = i`, a unit
(`New.HasPrimitiveRoot5040.skewUnitGenerator_spec`), and `E` is unramified at the finite places
over its maximal real subfield `E⁺`. In the comments such a field `E` is called stably unramified.
A place over `2` divides exactly one of `ω`, `ω̄`, so it is not fixed by conjugation. -/
class HasPrimitiveRoot5040 [IsCMField E] : Prop where
  /-- `E` contains a primitive root of unity of order `7! = 5040`. -/
  exists_primitive_root : ∃ ζ : E, IsPrimitiveRoot ζ 5040

end New
