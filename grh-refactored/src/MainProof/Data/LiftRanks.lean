module

public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.LiftIndices

/-!
# Ranks and the number of lifts

The stage index has cardinality `D.n j`.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) {w : FinPlace D.E}

lemma card_X : card (D.X j) = D.n j :=
  card_columnBasisIndex (by grind [n_apply])

end AdmissibleData

end ColumnDefs

end
