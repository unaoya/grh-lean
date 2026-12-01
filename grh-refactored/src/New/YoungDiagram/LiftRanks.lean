module

public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import New.YoungDiagram.LiftIndicesAndLabels
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists

/-!
# Ranks and the number of lifts

The stage index has cardinality `D.n j`, and the number of lifts is `2 * D.ϱ + 2`.
-/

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

namespace New.Data

section LiftKernelDefs

variable {P : Parameters} {D : Data P}

variable (D) in
/-- The number of lifts satisfies m = 2ϱ + 2, where ϱ = `New.Data.ϱ` is ⌊m/2⌋ − 1 truncated at
zero; so m is even and at least 2. -/
@[grind! .]
lemma m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2 := by grind [ϱ]

end LiftKernelDefs

end New.Data

end
