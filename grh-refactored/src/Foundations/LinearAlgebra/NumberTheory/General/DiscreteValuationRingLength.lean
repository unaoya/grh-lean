module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! # Length of principal quotients of discrete valuation rings -/

@[expose] public section

noncomputable section

namespace NumberFields

open Module IsDiscreteValuationRing

variable {O : Type*} [CommRing O] {a : O}

/-- O is a discrete valuation ring (in particular a domain). -/
class DVR (O : Type*) [CommRing O] extends IsDomain O, IsDiscreteValuationRing O

/-- The quotient ring O/aO. -/
abbrev QuotSpan (a : O) : Type _ := O ⧸ Ideal.span {a}

variable [DVR O]

@[simp]
lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a := Ring.ord_eq_addVal a

end NumberFields

end
