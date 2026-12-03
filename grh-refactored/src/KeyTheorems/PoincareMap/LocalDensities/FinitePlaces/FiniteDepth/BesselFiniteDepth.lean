module

public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors

/-!
# A weight for finite heads

The norms of the entries of a finite head define the multiplicative weight.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


namespace PoincareMap

open scoped Classical in
/-- The weight of a head `p 0, …, p (i - 1)` at the finite places: the product over `l < i` of the
`K`-th power of `√(genIndex D)`, where `D = p 0 * ⋯ * p l` and `genIndex D` is the inverse of the
factor by which multiplication by `D` scales Haar measure. It is `0` unless all these partial
products lie in the ring of integers `SemilocalField.O`. -/
noncomputable def finHeadWeight {A : Type*} [SemilocalField A] (K i : ℕ) (p : ℕ → Aˣ) : ℝ :=
  ∏ l ∈ Finset.range i,
    let D : A := ∏ a ∈ Finset.range (l + 1), (p a).1
    if D ∈ SemilocalField.O then √(genIndex D) ^ K else 0

end PoincareMap
