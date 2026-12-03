module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances

/-!
# Test rings from prevaluation rings

A test ring is reduced and absolutely integrally closed, with divisibility comparable after
an idempotent partition. An absolutely integrally closed prevaluation domain has these properties.
-/

open FormalSeries MatrixAlgebra

namespace Existence.Variety
end Existence.Variety

@[expose] public section

namespace Existence.Variety
open FormalSeries.Variety

section

variable (A : Type*) [CommRing A]

/-- A is a test ring: reduced, absolutely integrally closed, and any a, b admit an idempotent e
with a ∣ eb and b ∣ (1 − e)a. -/
structure IsTest extends IsAbsIntegrallyClosed A where
  /-- Any two elements of `A` are comparable for divisibility after a partition by an idempotent
  (`FormalSeries.Variety.IsComparableRing` for the identity map of `A`). -/
  isComparableRing : IsComparableRing (· : A → A)
  /-- The ring `A` has no nonzero nilpotent elements. -/
  isReduced : IsReduced A

end

open ValuationRing IsAbsIntegrallyClosed

variable {A : Type*} [CommRing A]

/-- An absolutely integrally closed domain `A` in which of any two elements one divides the other
(`PreValuationRing A`) is a test ring: the idempotent `e` can be taken to be `1` or `0`. -/
lemma isTest_of_preValuationRing [IsDomain A] [PreValuationRing A] [IsAbsIntegrallyClosed A] :
    IsTest A where
  toIsAbsIntegrallyClosed := inferInstance
  isComparableRing := by
    -- take `e = 1` if `a ∣ b` and `e = 0` if `b ∣ a`
    intro a b
    obtain h_dvd | h_dvd := dvd_total a b
    · exact ⟨1, .one, by simpa using h_dvd, by simp⟩
    · exact ⟨0, .zero, by simp, by simpa using h_dvd⟩
  isReduced := inferInstance

end Existence.Variety
