module

public import NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion

/-!
# Sets of auxiliary primes

The prime-norm and disjointness conditions shared by the congruence and Selmer constructions.

## Relation to the literature

Source: new. Conditions on the sets of auxiliary primes used in the construction of the good twists,
shown for this proof.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields

@[expose] public section




namespace GoodTwists

/-- A finite set `I` of places is auxiliary for `S` if every place of `I` has prime norm, neither it
nor its conjugate lies in `S`, and its conjugate lies outside `I`. -/
@[grind]
def IsAuxiliary {E : Type*} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S I : Finset (FinPlace E)) : Prop :=
  ∀ v ∈ I, v ∉ S ∧ v.q.Prime ∧ star v ∉ I ∧ star v ∉ S

end GoodTwists
