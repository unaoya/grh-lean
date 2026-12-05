module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower
public import Representations.SchurModule.YoungDiagram.General.ColumnCounts

/-! # Box counts for Weyl tableaux -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace SchurModule

open Finset Parameters

variable {P : Parameters} {s : ℕ}

open scoped Classical in
/-- In each column of height one there is exactly one box. In a low column, at most `r` boxes
carry indices in a set of size at most `r`, by column injectivity. -/
lemma sum_card_boxes_le {n' : Type} [Fintype n'] {κ : P.Φ s → ℕ → ℕ} {r : ℕ} (T : WeylIndex n' κ) (τ : P.Φ s)
    {I : Finset (n')} (hI : #I ≤ r) :
    ∑ h : Fin (Fintype.card n'), ∑ c : Fin (κ τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      heightOneColumns κ (Fintype.card n') τ + r * lowColumnCount κ (Fintype.card n') τ := by
  have h_height (h : Fin (Fintype.card n')) : ∑ c : Fin (κ τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if h.1 = 1 then κ τ h else 0) +
        r * if h.1 = 1 then 0 else κ τ h := by
    have h_col (c : Fin (κ τ h)) : #{b : Fin h | (T τ).1 h c b ∈ I} ≤ r :=
      (card_le_card_of_injOn _ (by simp [Set.MapsTo]) (tableau_col_injective T τ h c).injOn).trans
        hI
    split_ifs with h_one
    · simp [h_one, card_filter_add_card_filter_not]
    · simpa [h_one, mul_comm] using sum_le_card_nsmul univ _ _ fun c _ ↦ h_col c
  grw [sum_le_sum fun h _ ↦ h_height h]
  simp only [heightOneColumns, lowColumnCount, mul_sum, sum_range, sum_add_distrib, le_refl]

end SchurModule
