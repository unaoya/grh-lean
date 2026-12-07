module

public import MainProof.Data.MarkedPlaces

/-!
# Covering by the full mark at an exceptional prime

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower NumberFields PadicHodge

public section

namespace AdmissibleData

open scoped Classical in
/-- The full mark at an exceptional prime meets every conjugate pair induced by an a-place
and is disjoint from its conjugate. -/
lemma IsExceptional.isConjugateCoveringImage_fullMark {P : Parameters} {D : AdmissibleData P}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (he : D.IsExceptional p) :
    IsConjugateCoveringImage (D.fullMark (p := p)) D.aPlaces (inducedPlace (p := p)) := by
  classical
  let := D.cyclotomicPlaceOrder
  exact Parameters.isConjugateCoveringImage_firstConjugateImage_of_class_one
    (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) D.aPlaces
    (fun _ ↦ by simp [aPlaces]) he.chiK_eq_neg_one he.odd_o₀
    (D.m_even.two_dvd.trans he.m_dvd_orderOf)

end AdmissibleData
