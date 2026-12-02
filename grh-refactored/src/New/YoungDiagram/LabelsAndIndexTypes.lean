module

public import New.YoungDiagram.LiftIndicesAndLabels

/-!
# Row indices from numbers

The conversion from a numbered index to the corresponding row index.
-/

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The inverse of the numbering `New.Data.basisNumber`: the index in `New.Data.RowIndex` that has
number min(i, r − 1). -/
def rowIndexOfNumber (i : ℕ) : D.RowIndex := D.basisNumber.symm ⟨i ⊓ (D.r - 1), by grind⟩

/-- The number recovered from `i` is `min i (r - 1)`. -/
lemma basisNumber_rowIndexOfNumber_val (i : ℕ) :
    (D.basisNumber (D.rowIndexOfNumber i)).val = min i (D.r - 1) := by
  simp [rowIndexOfNumber]

/-- Below the rank `r`, conversion to a row index and back recovers `i`. -/
lemma basisNumber_rowIndexOfNumber_of_lt {i : ℕ} (hi : i < D.r) :
    (D.basisNumber (D.rowIndexOfNumber i)).val = i :=
  (D.basisNumber_rowIndexOfNumber_val i).trans (min_eq_left (by omega))

/-- At and above the rank `r`, the row index has the last number `r - 1`. -/
lemma basisNumber_rowIndexOfNumber_of_ge {i : ℕ} (hi : D.r ≤ i) :
    (D.basisNumber (D.rowIndexOfNumber i)).val = D.r - 1 :=
  (D.basisNumber_rowIndexOfNumber_val i).trans (min_eq_right (by omega))

end New.Data

end
