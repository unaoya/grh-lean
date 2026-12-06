module

public import NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings

/-! # Embedded CM fields with a primitive root of order 5040 -/

open NumberFields

@[expose] public section

namespace Selmer

/-- `E` is a CM number field with an embedding into the algebraic closure `Ω` of `ℚ`, and it
contains a primitive root of unity of order `7! = 5040` (`NumberFields.HasPrimitiveRoot5040`). -/
class CMFieldWithRoot5040 (E : Type*) [Field E] extends EmbeddedNumberField E,
  NumberField.IsCMField E, HasPrimitiveRoot5040 E

end Selmer
