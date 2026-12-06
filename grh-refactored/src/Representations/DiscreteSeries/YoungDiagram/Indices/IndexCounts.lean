module

public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-! # The size of the column basis at stage zero -/

open MatrixAlgebra

@[expose] public section


noncomputable section

namespace DiscreteSeries

/-- The basis index at stage zero has the initial column rank. -/
lemma card_columnBasisIndex_stage_zero {k : ℕ} (t : ℕ) (hk : 0 < k) :
    Fintype.card (ColumnBasisIndex (columnStageRank k t 0)) = k := by
  simpa only [columnStageRank, Nat.zero_mul, Nat.add_zero] using card_columnBasisIndex hk

end DiscreteSeries

end
