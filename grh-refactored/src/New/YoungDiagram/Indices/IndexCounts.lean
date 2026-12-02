module

public import New.YoungDiagram.Indices.LiftRanks

/-! # Cardinalities for the source and row indices -/

@[expose] public section

namespace New.Data

open Finset Nat Fintype

variable {P : Parameters} (D : Data P)

lemma card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- The row index with `D.t` extra positions has `D.r + D.t` elements. -/
lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by
  rw [Fintype.card_sum, card_rowIndex, Fintype.card_fin]

/-- If q singles out the basis indices whose number lies in [a, b), and b ≤ r, there are b − a of
them (natural subtraction). -/
lemma card_filter_basisNumber {q : D.RowIndex → Prop} [DecidablePred q] (a b : ℕ)
    (hq : ∀ x : D.RowIndex, q x ↔ ↑(D.basisNumber x) ∈ Ico a b) (hb : b ≤ D.r) :
    #{x : D.RowIndex | q x} = b - a := by
  -- The numbering `D.basisNumber` matches the set with the interval `Ico a b` inside `Fin D.r`.
  have h_lt : ∀ p ∈ Ico a b, p < D.r := fun p hp ↦ (mem_Ico.1 hp).right.trans_le hb
  calc #{x : D.RowIndex | q x}
    _ = #((Ico a b).attachFin h_lt) := card_equiv D.basisNumber (by simp [hq])
    _ = b - a := by rw [card_attachFin, card_Ico]

end New.Data
