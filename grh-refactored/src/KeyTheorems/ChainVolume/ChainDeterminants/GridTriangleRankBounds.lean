module

public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts

/-!
# Rank and sign bounds for grid triangles

The rank and weight inequalities for the blocks at the four corners of a grid square.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra.Exchange NumberFields.Exchange

@[expose] public section

namespace DiscreteSeries

open Fintype

/-- `card I + 1 + t ≤ 2 * halfGap` when the base rank is at most one block and
the block with its extra line fits in the half-gap. -/
lemma card_add_block_le_two_mul_halfGap {I : Type} [Fintype I] {r t halfGap : ℕ}
    (number : I ≃ Fin r) (h_rank : r ≤ t) (h_gap : t + 1 ≤ halfGap) :
    card I + 1 + t ≤ 2 * halfGap := by
  rw [Fintype.card_congr number, Fintype.card_fin]
  omega

/-- If the rank of the base and one added block fit in the weight gap, the rank in column `j`
fits in `j` times the gap. The additional `1` allows for the line in the second triangle. -/
private lemma card_gridTriangle_le_mul_gap {I : Type} [Fintype I] {t gap j : ℕ}
    (z : Bool) (hj : 1 ≤ j) (h_gap : card I + 1 + t ≤ gap) :
    card (GridNodeIndex I t z 0 j) ≤ j * gap := by
  have h_base : card I + z.toNat ≤ j * (card I + 1) := by
    calc
      _ ≤ card I + 1 := Nat.add_le_add_left z.toNat_le _
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (card I + 1) hj
  rw [card_gridNodeIndex, zero_mul, add_zero]
  calc
    _ ≤ j * (card I + 1) + j * t :=
      Nat.add_le_add h_base (Nat.mul_le_mul_left j (Nat.sub_le t z.toNat))
    _ = j * (card I + 1 + t) := (Nat.mul_add ..).symm
    _ ≤ j * gap := Nat.mul_le_mul_left j h_gap

/-- The two middle corners have equal rank. The top column has two additional
blocks relative to the bottom column. -/
lemma gridSquare_middle_rank {I : Type} [Fintype I] (t : ℕ) (z : Bool) (n : ℕ) :
    let low := GridNodeIndex I t z 0 n
    let middle := GridNodeIndex I t z 0 (n + 1)
    let high := GridNodeIndex I t z 0 (n + 1 + 1)
    card high = card low + 2 * (t - z.toNat) ∧ Even (card (middle ⊕ middle)) := by
  dsimp only
  constructor
  · simp only [card_gridNodeIndex, Nat.add_mul, one_mul]
    omega
  · rw [card_sum]
    exact ⟨_, rfl⟩

/-- The two middle corners of a grid square satisfy the negative-sign
and weight bounds required by the square identity. The bounds use the
rank of the base, the block length and the weight gap. -/
lemma gridSquare_middle_bounds {I : Type} [Fintype I]
    {r k t gap : ℕ} (number : I ≃ Fin r) (z : Bool) (i n : ℕ)
    (h_rank : r + 6 ≤ t) (h_gap : card I + 1 + t ≤ gap) :
    let J := GridNodeIndex I t z 0 (n + 1)
    let signs := Sum.elim (gridSignsAt number k t i z 0 (n + 1))
      (gridSignsAt number k t (i + 1) z 0 (n + 1))
    (2 * negCount signs + 2 ≤ card (J ⊕ J)) ∧
      (card (J ⊕ J) : ℤ) ≤ 2 * (↑((n + 1) * gap) : ℤ) + 2 * negCount signs := by
  dsimp only
  rw [negCount_sumElim, card_sum]
  have h_neg := negCount_gridSignsAt_add_lt number k t h_rank z i n
  have h_weight := card_gridTriangle_le_mul_gap (I := I) (t := t) (j := n + 1) z (Nat.succ_pos n) h_gap
  exact ⟨by omega, by omega⟩

/-- The two diagonals of a grid square have the same rank and number of
negative signs. Thus the middle-corner bounds apply also to the outer
corners. -/
lemma gridSquare_outer_bounds {I : Type} [Fintype I]
    {r k t gap : ℕ} (number : I ≃ Fin r) (z : Bool) (i n : ℕ)
    (h_rank : r + 6 ≤ t) (h_gap : card I + 1 + t ≤ gap) :
    let lower := GridNodeIndex I t z 0 n
    let upper := GridNodeIndex I t z 0 (n + 1 + 1)
    let middle := GridNodeIndex I t z 0 (n + 1)
    let outerSigns := Sum.elim (gridSignsAt number k t (i + 1) z 0 n)
      (gridSignsAt number k t i z 0 (n + 1 + 1))
    let middleSigns := Sum.elim (gridSignsAt number k t i z 0 (n + 1))
      (gridSignsAt number k t (i + 1) z 0 (n + 1))
    card (lower ⊕ upper) = 2 * card middle ∧
      negCount outerSigns = negCount middleSigns ∧
      (2 * negCount outerSigns + 2 ≤ card (lower ⊕ upper)) ∧
      (card (lower ⊕ upper) : ℤ) ≤ 2 * (↑((n + 1) * gap) : ℤ) + 2 * negCount outerSigns := by
  intro lower upper middle outerSigns middleSigns
  have h_cards : card (lower ⊕ upper) = 2 * card middle := by
    rw [card_sum]
    exact card_gridNodeIndex_add_card_gridNodeIndex (I := I) t z n
  have h_signs : negCount outerSigns = negCount middleSigns := by
    dsimp only [outerSigns, middleSigns]
    rw [negCount_sumElim, negCount_sumElim, add_comm]
    exact (negCount_gridSignsAt_add number k t z i n).symm
  obtain ⟨h_lower, h_upper⟩ := gridSquare_middle_bounds number z i n h_rank h_gap
  refine ⟨h_cards, h_signs, ?_, ?_⟩
  · rw [h_cards, h_signs]
    simpa only [card_sum, ← two_mul] using h_lower
  · rw [h_cards, h_signs]
    simpa only [card_sum, ← two_mul] using h_upper

end DiscreteSeries

end
