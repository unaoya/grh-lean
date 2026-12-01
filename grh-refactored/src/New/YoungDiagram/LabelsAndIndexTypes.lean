module

public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import New.YoungDiagram.LiftIndicesAndLabels
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists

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

end New.Data

end
