module

public import KeyTheorems.PoincareMap.BesselSeriesData.FillingDataAndTerms
public import KeyTheorems.PoincareMap.RealPlace.Basic.LocalBounds

/-!
# Local bounds for the Bessel functions of filling data

The main term uses the local sieve bound at every infinite place.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis ClassField DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap

/-- Each cut Bessel function of `S` satisfies its local sieve bounds at the indicated degree. -/
def BesselSeriesData.HasBesselLocalBounds {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    (S : BesselSeriesData E 𝔰) : Prop :=
  ∀ v : NumberField.InfinitePlace E,
    HasLocalBounds S.b ((S.besselSystem v).besselFn .cut)
      (S.besselSystem v).deg (S.besselSystem v).bandLimit

end PoincareMap
