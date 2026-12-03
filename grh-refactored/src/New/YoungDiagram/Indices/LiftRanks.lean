module

public import New.YoungDiagram.Indices.RowIndices

/-!
# Ranks and the number of lifts

The stage index has cardinality `D.n j`.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

lemma card_X : card (D.X j) = D.n j := by
  simpa using Nat.sub_add_cancel (by grind [n] : 1 ≤ D.n j)

end New.Data

end ColumnDefs

end
