module

public import New.YoungDiagram.Grids.GridNodes

/-! # Cardinalities and signs at grid corners -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

namespace New.Data

open Fintype Exchange

section Progression

attribute [local implicit_reducible] Data.GridIndex BlockIndex

/-- The two diagonals of the square with nodes `(i, n + 1)`, `(i, n + 2)`, `(i + 1, n)` and
`(i + 1, n + 1)` have the same number of negative signs. -/
lemma negCount_gridSigns_add {P : Parameters} (D : Data P) (z : Bool) {i n : ℕ} :
    negCount (D.gridSigns z i 0 (n + 1)) + negCount (D.gridSigns z (i + 1) 0 (n + 1)) =
      negCount (D.gridSigns z i 0 (n + 1 + 1)) + negCount (D.gridSigns z (i + 1) 0 n) := by
  simp_rw [negCount_gridSigns_eq_sum, ← Finset.sum_add_distrib]
  -- compare the parities of the exponents of `-1` entry by entry
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  grind [entrySign_eq_ite]

/-- Fewer than half of the signs `gridSigns` at the node `(0, n + 1)`, taken with the offsets `i`
and `i + 1`, are negative; both have the index set `GridIndex z 0 (n + 1)`. Only base entries can be
negative: the added blocks have sign `+1`. -/
lemma negCount_gridSigns_add_lt {P : Parameters} (D : Data P) (z : Bool) {i n : ℕ} :
    negCount (D.gridSigns z i 0 (n + 1)) + negCount (D.gridSigns z (i + 1) 0 (n + 1)) <
      card (D.GridIndex z 0 (n + 1)) := by
  have h_neg (j : ℕ) : negCount (D.gridSigns z j 0 (n + 1)) ≤ D.r + z.toNat := by
    simpa [negCount_gridSigns_eq_sum] using Finset.card_filter_le (.range (D.r + z.toNat)) _
  have h_block : D.r + z.toNat < D.t - z.toNat := by grind [D.r_add_six_le_t, z.toNat_le]
  rw [card_gridIndex]
  nlinarith [h_neg i, h_neg (i + 1)]

/-- The ranks along a row of the triangle form an arithmetic progression. -/
lemma card_gridIndex_add_card_gridIndex {P : Parameters} (D : Data P) (z : Bool) (n : ℕ) :
    card (D.GridIndex z 0 n) + card (D.GridIndex z 0 (n + 1 + 1)) =
      2 * card (D.GridIndex z 0 (n + 1)) := by
  simp +arith [card_gridIndex, add_mul]

/-- For either grid `z`, the index set `D.GridIndex z 0 1` of the node `(0, 1)` has more than twice
as many elements as the index set of the node `(0, 0)`, so Rallis' formula applies to the first lift
of each row. -/
lemma two_mul_card_gridIndex_zero_lt {P : Parameters} (D : Data P) (z : Bool) :
    2 * card (D.GridIndex z 0 0) < card (D.GridIndex z 0 1) := by
  rw [card_gridIndex, card_gridIndex]
  grind [Bool.toNat_le]

end Progression

variable {P : Parameters} {D : Data P}

/-- The two pairs of opposite corners of a square of the grid `z` have the same sum of ranks. -/
lemma card_gridIndex_square (z : Bool) (a b : ℕ) :
    card (D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1)) =
      card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
  cases z <;> simp [card_gridIndex] <;> grind

lemma subdiagonalCardEq (j : ℕ) :
    card (D.GridIndex true j (j + 1)) = card (D.GridIndex false (j + 1) j) := by
  obtain ⟨k, hk⟩ := D.t_odd
  simp only [card_gridIndex, hk, Bool.toNat_true, Bool.toNat_false]
  lia

lemma subdiagonalNegCountEq (j : ℕ) :
    negCount (D.gridSigns true 0 j (j + 1)) = negCount (D.gridSigns false 0 (j + 1) j) := by
  grind [negCount_gridSigns]

end New.Data
