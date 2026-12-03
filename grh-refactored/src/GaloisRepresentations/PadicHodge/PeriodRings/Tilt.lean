module

public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-! # Functoriality of the tilt -/

@[expose] public section

namespace New.Variety

open Ideal WittVector Metric Perfection PadicComplex RingHom Valuation Valued ValuationRing

variable {p : ℕ} [Fact p.Prime] {R R' : Type} [CommRing R] [CommRing R'] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : R')] (f : R →+* R')

/-- The tilt `PreTilt R p` is the inverse limit of `R / p` along `x ↦ x ^ p`. A ring homomorphism
`f : R → R'` induces the ring homomorphism `tiltMap f` between the tilts, which applies `f` modulo
`p` to each component. -/
def tiltMap : PreTilt R p →+* PreTilt R' p := map p (quotientMap _ f (by simp))

end New.Variety
