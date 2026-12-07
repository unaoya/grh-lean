module

public import MainProof.Data.LiftRanks
public import Representations.DiscreteSeries.YoungDiagram.Indices.IndexCounts

/-! # Cardinalities for the source and row indices -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

open Rows

namespace AdmissibleData

open Finset Nat Fintype

variable {P : Parameters} (D : AdmissibleData P)

/-- The row index with `D.t` extra positions has `D.r + D.t` elements. -/
lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by
  rw [Fintype.card_sum, card_rowIndex, Fintype.card_fin]

end AdmissibleData
