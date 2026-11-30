module

public import New.Spanning.Unfolding.Box

/-!
# Measurability of boxed points

The Schur estimate cuts the unfolding integrals to boxed points. This file proves that the cutoff
set is measurable.
-/

@[expose] public section

open NumberField

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- For admissible data the set of boxed points is measurable.
Rewritten using `residueDomain`, `isResidueDomain_residueDomain`. -/
lemma measurableSet_boxedPoints [S.IsAdmissible] : MeasurableSet S.boxedPoints := by
  have hD : S.IsResidueDomain S.residueDomain :=
    S.isResidueDomain_residueDomain
  refine hD.measurableSet_reducedPoints.inter ?_
  change MeasurableSet {y : InfinitePlace E → 𝔰.G₁ | ∀ v, besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)}
  measurability

end New.Filling
