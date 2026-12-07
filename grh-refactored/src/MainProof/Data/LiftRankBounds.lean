module

public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.Ranks

/-!
# Rank bounds for the principal-level lifts

`AdmissibleData.card_rowIndex_lt_blockLength` states that `Fintype.card D.RowIndex < D.t`.
The bound places the chosen rows and the added block in the stable range for the lift.
-/

@[expose] public section


namespace AdmissibleData

open CyclotomicTower Fintype

variable {P : Parameters} (D : AdmissibleData P)

/-- `card D.RowIndex < D.t` since the added block has length at least `r + 6`. -/
lemma card_rowIndex_lt_blockLength : card D.RowIndex < D.t := by
  rw [D.card_rowIndex]
  have h := D.r_add_six_le_t
  omega

end AdmissibleData
