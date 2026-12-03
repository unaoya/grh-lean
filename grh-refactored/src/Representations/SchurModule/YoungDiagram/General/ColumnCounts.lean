module

public import AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaJets

/-! # Truncated column counts -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace SchurModule

open Finset Real Nat

section

variable {Φ : Type*} [DecidableEq Φ] (κ : Φ → ℕ → ℕ) (N : ℕ)

/-- The number `a_τ` of columns of height one at `τ`, among the heights below `N`. Here `κ τ h` is
the number of columns of height `h` at the place `τ`. -/
def heightOneColumns (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 then κ τ h else 0

/-- The number `a'_τ` of low columns at `τ`, those whose height is below `N` and is not one. (A
diagram has no column of height zero; if `κ τ 0 ≠ 0`, these columns count here.) -/
def lowColumnCount (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 then 0 else κ τ h

/-- The number `l_τ` of boxes in the low columns at `τ`, those whose height is below `N` and is not
one. -/
def lowBoxCount (τ : Φ) : ℕ := ∑ h ∈ range N, h * if h = 1 then 0 else κ τ h

/-- The diagrams `κ` without their columns of height one at the places of the set `ev`, the marked
places. -/
def eraseHeightOne (ev : Finset Φ) (τ : Φ) (h : ℕ) : ℕ :=
  if h = 1 ∧ τ ∈ ev then 0 else κ τ h

lemma eraseHeightOne_empty : eraseHeightOne κ ∅ = κ := by
  ext τ h
  simp [eraseHeightOne]

end

section

variable {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : ℕ)

/-- The number `boxes κ N` of boxes in the columns of height below `N` is the sum over the places
`τ` of `heightOneColumns κ N τ`, the columns of height one, and `lowBoxCount κ N τ`, the boxes in
the columns of other height below `N`. -/
lemma boxes_eq_sum :
    (boxes κ N : ℝ) = ∑ τ : Φ, (heightOneColumns κ N τ + lowBoxCount κ N τ : ℝ) := by
  have h_split (τ : Φ) (h : ℕ) :
      h * κ τ h = (if h = 1 then κ τ h else 0) + h * if h = 1 then 0 else κ τ h := by grind
  simp only [boxes, heightOneColumns, lowBoxCount, ← Nat.cast_add, ← Nat.cast_sum,
    ← sum_add_distrib, ← h_split]

end

end SchurModule
