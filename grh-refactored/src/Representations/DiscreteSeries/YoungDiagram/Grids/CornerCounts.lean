module

public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters

/-! # Cardinalities and signs at grid corners -/

open MatrixAlgebra NumberFields.Exchange

@[expose] public section


namespace DiscreteSeries

open Finset Fintype AdmissibleData

variable {I : Type} [Fintype I]

section Signs

variable {r : ℕ} (number : I ≃ Fin r)

/-- Only numbered base entries can contribute a negative sign at a grid node. -/
lemma negCount_gridSignsAt_eq_sum (k t o : ℕ) (z : Bool) (i j : ℕ) :
    negCount (gridSignsAt number k t o z i j) =
      ∑ n ∈ range (r + z.toNat), (if entrySign o j (n + 1 - k) = -1 then 1 else 0) := by
  rw [negCount, Fintype.card_subtype, card_filter,
    ← (gridBlockEquivAt number t z i j).symm.sum_comp, sum_range]
  simp [gridSignsAt, gridSignsOnBlocks, -sum_boole]
  rfl

/-- At offset zero the signs are negative at the alternating base entries beyond the cut. -/
lemma negCount_gridSignsAt (k t m : ℕ) (h_rank : r + 1 = k + m) (z : Bool) (i j : ℕ) :
    negCount (gridSignsAt number k t 0 z i j) = (m - j + z.toNat) / 2 := by
  have h_count (N : ℕ) :
      ∑ n ∈ range N, (if entrySign 0 j (n + 1 - k) = -1 then 1 else 0) =
        (N + 1 - k - j) / 2 := by
    induction N with
    | zero => grind [sum_range_zero]
    | succ N ih => grind [entrySign_eq_ite, units_ne_neg_self, sum_range_succ]
  rw [negCount_gridSignsAt_eq_sum, h_count]
  cases z <;> simp <;> omega

/-- The two diagonals of a square in the triangle have equal total negative counts. -/
lemma negCount_gridSignsAt_add (k t : ℕ) (z : Bool) (i n : ℕ) :
    negCount (gridSignsAt number k t i z 0 (n + 1)) +
      negCount (gridSignsAt number k t (i + 1) z 0 (n + 1)) =
    negCount (gridSignsAt number k t i z 0 (n + 1 + 1)) +
      negCount (gridSignsAt number k t (i + 1) z 0 n) := by
  simp_rw [negCount_gridSignsAt_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  grind [entrySign_eq_ite]

/-- The two offsets at a node in the first row have fewer negative signs in total
than the node has indices. -/
lemma negCount_gridSignsAt_add_lt (k t : ℕ) (h_rank : r + 6 ≤ t) (z : Bool) (i n : ℕ) :
    negCount (gridSignsAt number k t i z 0 (n + 1)) +
      negCount (gridSignsAt number k t (i + 1) z 0 (n + 1)) <
    card (GridNodeIndex I t z 0 (n + 1)) := by
  have h_neg (o : ℕ) : negCount (gridSignsAt number k t o z 0 (n + 1)) ≤ r + z.toNat := by
    simpa [negCount_gridSignsAt_eq_sum] using Finset.card_filter_le (.range (r + z.toNat)) _
  have h_card : card I = r := by simpa using Fintype.card_congr number
  have h_block : r + z.toNat < t - z.toNat := by grind [z.toNat_le]
  rw [card_gridNodeIndex, h_card]
  nlinarith [h_neg i, h_neg (i + 1)]

/-- The matching subdiagonal nodes in the two grids have the same negative count. -/
lemma negCount_gridSignsAt_subdiagonal (k t m : ℕ) (h_rank : r + 1 = k + m) (j : ℕ) :
    negCount (gridSignsAt number k t 0 true j (j + 1)) =
      negCount (gridSignsAt number k t 0 false (j + 1) j) := by
  rw [negCount_gridSignsAt number k t m h_rank, negCount_gridSignsAt number k t m h_rank]
  simp
  omega

end Signs

/-- The ranks along the first row of the triangle form an arithmetic progression. -/
lemma card_gridNodeIndex_add_card_gridNodeIndex (t : ℕ) (z : Bool) (n : ℕ) :
    card (GridNodeIndex I t z 0 n) + card (GridNodeIndex I t z 0 (n + 1 + 1)) =
      2 * card (GridNodeIndex I t z 0 (n + 1)) := by
  simp +arith [add_mul]

/-- At the first step the larger node has more than twice the rank of the base. -/
lemma two_mul_card_gridNodeIndex_zero_lt (t : ℕ) (h_rank : card I + 6 ≤ t) (z : Bool) :
    2 * card (GridNodeIndex I t z 0 0) < card (GridNodeIndex I t z 0 1) := by
  rw [card_gridNodeIndex, card_gridNodeIndex]
  grind [Bool.toNat_le]

/-- The two pairs of opposite corners of a square have the same sum of ranks. -/
lemma card_gridNodeIndex_square (t : ℕ) (z : Bool) (a b : ℕ) :
    card (GridNodeIndex I t z a b ⊕ GridNodeIndex I t z (a + 1) (b + 1)) =
      card (GridNodeIndex I t z a (b + 1) ⊕ GridNodeIndex I t z (a + 1) b) := by
  cases z <;> simp <;> grind

/-- The matching subdiagonal nodes in the two grids have the same rank. -/
lemma card_gridNodeIndex_subdiagonal {t : ℕ} (ht : Odd t) (j : ℕ) :
    card (GridNodeIndex I t true j (j + 1)) = card (GridNodeIndex I t false (j + 1) j) := by
  obtain ⟨k, hk⟩ := ht
  simp only [card_gridNodeIndex, hk, Bool.toNat_true, Bool.toNat_false]
  lia

end DiscreteSeries

end
