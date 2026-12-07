module

public import MainProof.Data.HermitianSpaces
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Defs

/-! # LiftRankBounds -/

section LiftRankBounds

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
end

end LiftRankBounds
