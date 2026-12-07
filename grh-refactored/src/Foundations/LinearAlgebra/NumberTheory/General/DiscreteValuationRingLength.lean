module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! # Length of principal quotients of discrete valuation rings -/

@[expose] public section

noncomputable section

/-- The length of the quotient by a principal ideal in a discrete valuation ring is the
additive valuation of the generator. -/
lemma Module.length_quotient_span_singleton_eq_addVal {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (a : R) :
    Module.length R (R ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal R a :=
  Ring.ord_eq_addVal a

namespace NumberFields

variable {O : Type*} [CommRing O]

/-- The quotient ring O/aO. -/
abbrev QuotSpan (a : O) : Type _ := O ⧸ Ideal.span {a}

end NumberFields

end
