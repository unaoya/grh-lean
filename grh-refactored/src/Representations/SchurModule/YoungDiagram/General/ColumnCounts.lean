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

/-- Erasing the columns of height one at `S` leaves the truncated count unchanged at every
other place. -/
lemma heightOneColumns_eraseHeightOne_eq_ite (S : Finset Φ) (τ : Φ) :
    heightOneColumns (eraseHeightOne κ S) N τ = if τ ∈ S then 0 else heightOneColumns κ N τ := by
  by_cases hτ : τ ∈ S
  · simp [heightOneColumns, eraseHeightOne, hτ]
  · simp [heightOneColumns, eraseHeightOne, hτ]

end

/-- A single column height contributes at least its height times a lower bound on its count. -/
lemma mul_le_lowBoxCount_of_column {Φ : Type*} (κ : Φ → ℕ → ℕ) (τ : Φ) {N k w : ℕ}
    (hk : k < N) (hk₁ : k ≠ 1) (hw : w ≤ κ τ k) : k * w ≤ lowBoxCount κ N τ := by
  calc
    k * w ≤ k * (if k = 1 then 0 else κ τ k) := by
      simpa only [ite_eq_right hk₁] using Nat.mul_le_mul_left k hw
    _ ≤ lowBoxCount κ N τ :=
      single_le_sum (f := fun h ↦ h * (if h = 1 then 0 else κ τ h)) (by simp)
        (mem_range.mpr hk)

/-- Summing a uniform column bound with one exceptional height bounds the low column count. -/
lemma lowColumnCount_le_of_columnBound {Φ : Type*} (κ : Φ → ℕ → ℕ) (τ : Φ)
    {N k w₁ gap : ℕ}
    (h : ∀ i < N, i ≠ 1 → κ τ i ≤ (if i = k then w₁ else 0) + gap) :
    lowColumnCount κ N τ ≤ w₁ + N * gap := by
  calc
    lowColumnCount κ N τ ≤ ∑ i ∈ range N, ((if i = k then w₁ else 0) + gap) := by
      apply sum_le_sum
      intro i hi
      by_cases h₁ : i = 1
      · simp [h₁]
      · exact (ite_eq_right h₁).trans_le (h i (mem_range.mp hi) h₁)
    _ = (if k < N then w₁ else 0) + N * gap := by
      simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right (by split <;> simp) _

/-- Weighting the column bound by height bounds the number of boxes in the low columns. -/
lemma lowBoxCount_le_of_columnBound {Φ : Type*} (κ : Φ → ℕ → ℕ) (τ : Φ) {N k w₁ gap : ℕ}
    (h : ∀ i < N, i ≠ 1 → κ τ i ≤ (if i = k then w₁ else 0) + gap) :
    lowBoxCount κ N τ ≤ k * w₁ + (N * (N - 1) / 2) * gap := by
  calc
    lowBoxCount κ N τ ≤ ∑ i ∈ range N, i * ((if i = k then w₁ else 0) + gap) := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      by_cases h₁ : i = 1
      · simp [h₁]
      · exact (ite_eq_right h₁).trans_le (h i (mem_range.mp hi) h₁)
    _ = (if k < N then k * w₁ else 0) + (N * (N - 1) / 2) * gap := by
      simp [mul_add, sum_add_distrib, mul_ite, ← sum_mul, sum_range_id]
    _ ≤ _ := Nat.add_le_add_right (by split <;> simp) _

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
