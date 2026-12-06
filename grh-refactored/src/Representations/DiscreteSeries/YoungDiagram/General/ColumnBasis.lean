module

public import Foundations.LinearAlgebra.Speed

/-!
# Basis indices of the column spaces

The column basis of rank `rank` has `rank - 1` indices and a distinguished last index.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section


namespace DiscreteSeries

/-- The column rank at stage `j), with initial rank `k` and block length `t`. -/
def columnStageRank (k t j : ℕ) : ℕ := k + j * (t + 1)

/-- The first `rank - 1` column indices together with the distinguished last index. -/
abbrev ColumnBasisIndex (rank : ℕ) : Type := Fin (rank - 1) ⊕ Unit

/-- The column basis at positive rank has that cardinality. -/
lemma card_columnBasisIndex {rank : ℕ} (h : 0 < rank) :
    Fintype.card (ColumnBasisIndex rank) = rank := by
  simpa [ColumnBasisIndex] using Nat.sub_add_cancel h

end DiscreteSeries
