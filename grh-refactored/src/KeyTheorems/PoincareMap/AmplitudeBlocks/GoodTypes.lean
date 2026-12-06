module

public import KeyTheorems.PoincareMap.BesselSeriesData.FillingDataAndTerms
public import Representations.FiniteGL.BadTypeCoefficients

/-!
# The good idempotents of the filling residue groups

## Relation to the literature

Source: variant of known. These idempotents are sums of central character idempotents selected by
the allowed polynomial labels.
-/

open FiniteGL MatrixAlgebra NumberFields

@[expose] public section

namespace PoincareMap.BesselSeriesData

open Matrix Finset Fintype

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

open scoped Classical in
/-- At level prime `i`, the sum of the label idempotents for the tuples allowed by `M`. -/
noncomputable def goodIdempotentAbove (S : BesselSeriesData E 𝔰) (M : ℕ) (i : Fin 2) :
    MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :=
  ∑ c ∈ goodTuples M (Fintype.card 𝔰.BesselIndex),
    tupleIdem (k := fun w : S.chosenPlaces i ↦ ResField w.val) 𝔰.BesselIndex c

/-- The sum selecting the allowed tuples is a central idempotent. -/
lemma isCentralProj_goodIdempotentAbove (S : BesselSeriesData E 𝔰) (M : ℕ) (i : Fin 2) :
    IsCentralProj (S.goodIdempotentAbove M i) := by
  classical
  exact isCentralProj_sum_tupleIdem

end PoincareMap.BesselSeriesData

end
