module

public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts

/-!
# Scaling from height-one columns at marked places

## Relation to the literature

Source: new.
-/

@[expose] public section

open DiscreteSeries Finset

namespace SchurModule

/-- Summing the height-one columns over indices inducing a mark gives the sum of the
scaled fiber sizes of the marked places. -/
lemma sum_heightOneColumns_columnCountsAt_filterPreimage {Φ : Type} {L : Type*} [Fintype Φ]
    [DecidableEq Φ] [DecidableEq L] (k t gap a : ℕ) (aPlaces : Finset Φ) (firstWeight : Φ → ℕ)
    (induce : Φ → L) (marks : Finset L) {N : ℕ} (h_rank : 1 < N) :
    (∑ τ ∈ univ.filterPreimage induce marks,
      (heightOneColumns (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N τ : ℝ)) =
      ∑ l ∈ marks, (aPlaces.scaledFiberCard induce a l : ℝ) := by
  rw [sum_heightOneColumns_columnCountsAt k t gap a aPlaces firstWeight h_rank]
  have h_inter : aPlaces ∩ univ.filterPreimage induce marks = aPlaces.filterPreimage induce marks := by
    simp only [Finset.filterPreimage, Finset.inter_filter, Finset.inter_univ]
  rw [h_inter, ← Nat.cast_sum, Finset.sum_scaledFiberCard, Nat.cast_mul]

end SchurModule
