module

public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings

/-! # CM types with a distinguished infinite place -/

open MatrixAlgebra NumberFields

@[expose] public section

namespace NumberFields

open NumberField

/-- A choice of one complex embedding Φ_v for each infinite place v of E, together with a base
place v₀; E has at least two infinite places.
It extends `CMType E`, so E is a CM number field. -/
class CMBase (E : Type*) [Field E] extends CMType E, Nontrivial (InfinitePlace E) where
  /-- The base infinite place of `E`. -/
  v₀ : InfinitePlace E

export NumberFields.CMBase (v₀)

end NumberFields
