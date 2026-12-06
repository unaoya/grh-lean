module

public import KeyTheorems.PoincareMap.BesselSeriesData.Box.UnfoldingBox

/-!
# Measurability of boxed points

The Schur estimate cuts the unfolding integrals to boxed points. This file proves that the cutoff
set is measurable.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

open NumberField

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- For admissible data the set of boxed points is measurable. -/
lemma measurableSet_boxedPoints [S.HasLevelAndSizeBounds] : MeasurableSet S.boxedPoints := by
  have hD : S.IsResidueDomain S.residueDomain :=
    S.isResidueDomain_residueDomain
  refine hD.measurableSet_reducedPoints.inter ?_
  change MeasurableSet {y : InfinitePlace E → 𝔰.G₁ | ∀ v, besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)}
  measurability

end PoincareMap.BesselSeriesData
