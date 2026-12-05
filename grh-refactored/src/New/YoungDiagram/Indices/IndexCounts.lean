module

public import New.YoungDiagram.Indices.LiftRanks

/-! # Cardinalities for the source and row indices -/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace DiscreteSeries

/-- The basis index at stage zero has the initial column rank. -/
lemma card_columnBasisIndex_stage_zero {k : ℕ} (t : ℕ) (hk : 0 < k) :
    Fintype.card (ColumnBasisIndex (columnStageRank k t 0)) = k := by
  simpa only [columnStageRank, Nat.zero_mul, Nat.add_zero] using card_columnBasisIndex hk

end DiscreteSeries

namespace New.Data

open Finset Nat Fintype

variable {P : Parameters} (D : Data P)

/-- The row index with `D.t` extra positions has `D.r + D.t` elements. -/
lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by
  rw [Fintype.card_sum, card_rowIndex, Fintype.card_fin]

end New.Data
