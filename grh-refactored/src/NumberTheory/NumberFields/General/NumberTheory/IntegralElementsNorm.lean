module

public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-!
# Norm bounds for integral elements in ultrametric fields

The image of an element integral over the integers has norm at most one in an ultrametric field.
The specialisation to algebraic integers is used to associate a prime to an embedding.
-/

open MatrixAlgebra NumberFields

@[expose] public section

open NumberField Valued NormedField Valuation

namespace NumberFields

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)

omit [Fact p.Prime] [CharZero F] [PadicField F p] in
lemma norm_le_one_of_isIntegral {R : Type*} [CommRing R] (ι : R →+* F) {x : R}
    (hx : IsIntegral ℤ x) : ‖ι x‖ ≤ 1 :=
  -- The valuation ring of `‖ι ·‖` is integrally closed in `R`.
  (integer.integers (valuation.comap ι)).mem_of_integral hx.tower_top

omit [NumberField E] [CharZero F] in
lemma norm_ringOfIntegers_le (x : 𝓞 E) : ‖σ x‖ ≤ 1 := norm_le_one_of_isIntegral σ x.prop

end NumberFields
