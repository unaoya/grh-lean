module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed

/-! # Absolutely integrally closed local rings from an algebraically closed field -/

open FormalSeries MatrixAlgebra

@[expose] public section

namespace FormalSeries.Variety

open IsLocalRing ValuationRing IsLocalization IsAbsIntegrallyClosed Ideal

variable (K : Type*) [Field K] [IsAlgClosed K]

/-- An algebraically closed field is an absolutely integrally closed local domain. -/
instance : IsAbsIntegrallyClosedLocal K := {}

/-- A valuation subring of an algebraically closed field is an absolutely integrally closed local
domain. -/
instance (V : ValuationSubring K) : IsAbsIntegrallyClosedLocal V := {of_isIntegrallyClosedIn K with}

variable {A : Type*} [CommRing A]

/-- The residue field of an absolutely integrally closed local domain is algebraically closed. -/
instance [IsAbsIntegrallyClosedLocal A] : IsAlgClosed (ResidueField A) :=
  isAlgClosed (.of_surjective residue_surjective)

/-- Let `f : E → B` satisfy `FormalSeries.Variety.IsComparableRing`: any `a`, `b` in `B` have an idempotent
`e` of `E` with `a ∣ f e * b` and `b ∣ (1 - f e) * a`. Then an element `g` outside a maximal ideal
`m` divides some `f e` outside `m` with `e` idempotent. -/
lemma exists_dvd_idempotent_of_notMem {E B : Type*} [Mul E] [CommRing B] {f : E → B}
    (h_compare : IsComparableRing f) {m : Ideal B} {g : B} (hm : IsMaximal m) (hg : g ∉ m) :
    ∃ e : E, f e ∉ m ∧ IsIdempotentElem e ∧ g ∣ f e := by
  -- Write `b * g + d = 1` with `d ∈ m`, and compare `g` with `d`.
  obtain ⟨b, d, hd, h_one⟩ := hm.exists_inv hg
  obtain ⟨e, he, ⟨a, ha⟩, h_dvd⟩ := h_compare g d
  refine ⟨e, fun hfe ↦ hg ?_, he, a + b * f e, ?_⟩
  · -- `g = (1 - f e) * g + f e * g`; the first term is a multiple of `d ∈ m`, and `f e ∈ m`
    -- would put the second in `m`.
    have h_split : g = (1 - f e) * g + f e * g := by ring
    rw [h_split]
    exact add_mem (mem_of_dvd _ h_dvd hd) (mul_mem_right g _ hfe)
  · -- `f e = f e * (b * g + d)` and `f e * d = g * a`.
    linear_combination ha - f e * h_one

end FormalSeries.Variety
