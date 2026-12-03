module

public import New.YoungDiagram.Indices.LiftRanks
public import New.YoungDiagram.Weights.Weights

/-!
# Box bound for the source diagram

The columns below the rank of the source carry at most `D.a` boxes at each infinite place.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

open Finset

/-- At each infinite place `τ`, the sum over heights `h` below the rank of `X_0` of
`h * D.columnCount τ h` is at most `a = D.a`. Here `D.columnCount τ h` counts the columns of height
`h` in the Young diagram of the weight of `D`. So that diagram has at most `a` boxes in those
columns. -/
lemma sum_height_mul_columnCount_le {P : Parameters} (D : Data P) (τ : D.Φ) :
    ∑ h ∈ range (Fintype.card (D.X 0)), h * D.columnCount τ h ≤ D.a := by
  -- The rank is `k`, and below height `k` only columns of height `1` occur, at most `a` of them.
  have h_zero (h : ℕ) (h_lt : h ∈ range D.k) (h_ne : h ≠ 1) : h * D.columnCount τ h = 0 := by
    grind [columnCount]
  rw [card_X, Data.n_apply_zero, sum_eq_ite 1 h_zero]
  grind [columnCount]

end New.Data
