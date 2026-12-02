module

public import New.PoincareMap.Data.Box.UnfoldingBox

/-!
# Measurability of boxed points

The Schur estimate cuts the unfolding integrals to boxed points. This file proves that the cutoff
set is measurable.
-/

@[expose] public section

open NumberField

namespace New.BesselSeriesData

open New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- For admissible data the set of boxed points is measurable. -/
lemma measurableSet_boxedPoints [S.HasLevelAndSizeBounds] : MeasurableSet S.boxedPoints := by
  have hD : S.IsResidueDomain S.residueDomain :=
    S.isResidueDomain_residueDomain
  refine hD.measurableSet_reducedPoints.inter ?_
  change MeasurableSet {y : InfinitePlace E → 𝔰.G₁ | ∀ v, besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)}
  measurability

end New.BesselSeriesData
