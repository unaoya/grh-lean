module

public import New.YoungDiagram.Indices.RowIndices

/-!
# Row indices from numbers

The conversion from a numbered index to the corresponding row index.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The inverse of the numbering `New.Data.basisNumber`: the index in `New.Data.RowIndex` that has
number min(i, r − 1). -/
def rowIndexOfNumber (i : ℕ) : D.RowIndex := D.basisNumber.symm ⟨i ⊓ (D.r - 1), by grind⟩

/-- The standard inverse numbering caps at the last basis number `D.r - 1`. -/
lemma rowIndexOfNumber_eq_indexOfCappedNumber (i : ℕ) :
    D.rowIndexOfNumber i =
      indexOfCappedNumber D.basisNumber ⟨D.r - 1, by grind⟩ i :=
  rfl

end New.Data

end
