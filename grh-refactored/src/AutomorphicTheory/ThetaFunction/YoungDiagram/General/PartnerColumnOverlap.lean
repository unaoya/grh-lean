module

public import AutomorphicTheory.ThetaFunction.YoungDiagram.General.DiagramWeightBounds
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts

/-!
# Column overlap at places in distinct classes

## Relation to the literature

Source: new.
-/

public section

namespace ThetaFunction

open Finset SchurModule

/-- If the height-one places and the exceptional box-count places each belong to one
class, two places in distinct classes have column overlap at most `3u` at exponent zero. -/
lemma columnBoxOverlapBound_zero_le_of_ne_placeClass
    {Φ : Type} {C : Type*} [Fintype Φ] [DecidableEq Φ] (cls : Φ → C)
    (aClass bClass : C) (aPlaces bPlaces : Finset Φ)
    (ha : ∀ τ ∈ aPlaces, cls τ = aClass) (hb : ∀ τ ∈ bPlaces, cls τ = bClass)
    (k t gap a p N : ℕ) (firstWeight : Φ → ℕ) (h_rank : 1 < N)
    (τ τ' : Φ) (h_class : cls τ' ≠ cls τ) (u : ℝ)
    (h_columns : ∀ v, (lowColumnCount
      (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ) ≤ u)
    (h_boxes : ∀ v ∉ bPlaces, (lowBoxCount
      (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N v : ℝ) ≤ u) :
    columnBoxOverlapBound p
      (columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)) N ∅ τ τ' 0 ≤ 3 * u := by
  have outside {S : Finset Φ} {c : C} (hS : ∀ v ∈ S, cls v = c) : τ ∉ S ∨ τ' ∉ S := by
    by_cases hτ : τ ∈ S
    · exact .inr (fun hτ' ↦ h_class ((hS τ' hτ').trans (hS τ hτ).symm))
    · exact .inl hτ
  refine columnBoxOverlapBound_zero_le p _ N ∅ τ τ' (h_columns τ) (h_columns τ') ?_
    ((outside hb).imp (h_boxes τ) (h_boxes τ'))
  obtain hτ | hτ' := outside ha
  · exact .inl (by simp [heightOneColumns_eraseHeightOne_at_rank k t gap a aPlaces firstWeight
      h_rank, hτ])
  · exact .inr (by simp [heightOneColumns_eraseHeightOne_at_rank k t gap a aPlaces firstWeight
      h_rank, hτ'])

end ThetaFunction

end
