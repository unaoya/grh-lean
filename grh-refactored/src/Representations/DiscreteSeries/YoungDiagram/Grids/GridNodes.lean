module

public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import Representations.DiscreteSeries.YoungDiagram.General.GridMatching
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts

/-! # Signs and matchings of diagonal grid nodes -/

open MatrixAlgebra MatrixAlgebra.Exchange NumberFields.Exchange

@[expose] public section


noncomputable section

namespace DiscreteSeries

open Fintype

/-- The larger diagonal node has one more index than the smaller diagonal node.
The two block lengths differ by opposite unit shifts. -/
lemma card_gridNodeIndex_diagonal {I : Type} [Fintype I] {t : ℕ} (ht : 0 < t) (j : ℕ) :
    card (GridNodeIndex I t true j j) = card (GridNodeIndex I t false j j ⊕ Unit) := by
  have h_blocks : j * (t + 1) + j * (t - 1) = j * t + j * t := by
    zify [ht]
    ring
  simp only [card_sum, card_unit, card_gridNodeIndex, Bool.toNat_true, Bool.toNat_false,
    add_zero, tsub_zero]
  omega

/-- The extra sign balances the negative counts of the two diagonal nodes. -/
lemma negCount_gridSignsAt_diagonal {I : Type} [Fintype I] {r k m : ℕ} (number : I ≃ Fin r)
    (h_rank : r + 1 = k + m) (hm : Even m) (t j : ℕ) :
    negCount (gridSignsAt number k t 0 true j j) =
      negCount (Sum.elim (gridSignsAt number k t 0 false j j) fun _ : Unit ↦ (-1) ^ min j m) := by
  have h_extra : negCount (fun _ : Unit ↦ (-1) ^ min j m) = min j m % 2 := by
    rcases Nat.even_or_odd (min j m) with h_even | h_odd
    · simp [negCount, h_even.neg_one_pow, Nat.even_iff.1 h_even]
    · simp [negCount, h_odd.neg_one_pow, Nat.odd_iff.1 h_odd]
  rw [negCount_sumElim, negCount_gridSignsAt number k t m h_rank, negCount_gridSignsAt number k t m h_rank, h_extra]
  have h_parity := Nat.even_iff.1 hm
  simp only [Bool.toNat_true, Bool.toNat_false, add_zero, Nat.min_def]
  split_ifs <;> omega

/-- Match the signs on each diagonal in the two consecutive grid numberings. -/
def orderedGridDiagonalMatching {I : Type} [Fintype I] {r k t m : ℕ}
    (number : I ≃ Fin r) (h_rank : r + 1 = k + m) (hm : Even m) (ht : 0 < t) (j : ℕ) :
    GridNodeIndex I t true j j ≃ GridNodeIndex I t false j j ⊕ Unit :=
  orderedSignMatching (gridIndexNumberAt number t true j j)
    (gridBaseNumber (gridIndexNumberAt number t false j j) true)
    (card_gridNodeIndex_diagonal ht j) (negCount_gridSignsAt_diagonal number h_rank hm t j)

/-- The matching on a diagonal preserves the grid signs, including the sign of the extra point. -/
lemma orderedGridDiagonalMatching_spec {I : Type} [Fintype I] {r k t m : ℕ}
    (number : I ≃ Fin r) (h_rank : r + 1 = k + m) (hm : Even m) (ht : 0 < t) (j : ℕ) :
    Sum.elim (gridSignsAt number k t 0 false j j) (fun _ : Unit ↦ (-1) ^ min j m) ∘
      orderedGridDiagonalMatching number h_rank hm ht j = gridSignsAt number k t 0 true j j :=
  orderedSignMatching_spec (gridIndexNumberAt number t true j j)
    (gridBaseNumber (gridIndexNumberAt number t false j j) true)
    (card_gridNodeIndex_diagonal ht j) (negCount_gridSignsAt_diagonal number h_rank hm t j)

/-- The extra base index at the origin of the enlarged grid has positive sign
when its rank excess is even. -/
lemma gridSignsAt_true_zero {I : Type} {r k t : ℕ} (number : I ≃ Fin r)
    (h_even : Even (r + 1 - k)) :
    gridSignsAt number k t 0 true 0 0 =
      Sum.elim (gridSignsAt number k t 0 false 0 0) 1 := by
  ext1 (x | x)
  · rfl
  · have h_sign : AdmissibleData.entrySign 0 0 (r + (finOneEquiv.symm x : ℕ) + 1 - k) = 1 := by
      simp [AdmissibleData.entrySign_eq_ite, Nat.even_iff.1 h_even]
    exact h_sign

/-- Up to the last stage, diagonal matching preserves the signs of the small
grid with the additional sign `(-1)^j`. -/
lemma sumElim_gridSignsAt_comp_gridDiagonalEquivAt_symm
    {I : Type} [Fintype I] {r k t m : ℕ} (number : I ≃ Fin r)
    (h_rank : r + 1 = k + m) (hm : Even m) (ht : 0 < t)
    {j : ℕ} (hj : j ≤ m) :
    Sum.elim (gridSignsAt number k t 0 false j j) (fun _ : Unit ↦ (-1) ^ j) ∘
        (gridDiagonalEquivAt t (orderedGridDiagonalMatching number h_rank hm ht) j).symm =
      gridSignsAt number k t 0 true j j := by
  cases j with
  | zero =>
    have h_excess : r + 1 - k = m := by omega
    exact (gridSignsAt_true_zero (t := t) number (h_excess.symm ▸ hm)).symm
  | succ j =>
    simpa only [min_eq_left hj] using!
      (orderedGridDiagonalMatching_spec number h_rank hm ht (j + 1))

end DiscreteSeries

end
