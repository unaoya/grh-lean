module

public import Foundations.LinearAlgebra.General.LinearAlgebra.WeightsAndPolynomials

/-!
# Costs of the rows and boxes of a lift diagram

A diagram given by its column multiplicities has a sum of the costs of its first rows.
The main row lengths come from one long row and a block of equally long short rows.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra

@[expose] public section



noncomputable section

namespace ThetaLift

open Finset Real

/-- Row zero carries the long row. Each of the first `k` rows carries a short row. -/
def rowMainLengthAt (k long short i : ℕ) : ℕ :=
  (if i = 0 then long else 0) + (if i < k then short else 0)

/-- Sum the jet costs of the first `n` rows at each place, reading the column counts
at heights less than the following rank `nNext`. -/
def rowSizeSumAt {Φ : Type} [Fintype Φ] (n nNext : ℕ) (columnCount : Φ → ℕ → ℕ)
    (jetCost : ℕ → ℝ) : ℝ :=
  ∑ τ : Φ, ∑ i ∈ range n, jetCost (diagramWeight (fun _ ↦ nNext) columnCount (τ, i))

/-- The cost per added box at lengths at most `maxLength` is
`log (maxLength + 1) + log levelRatio`. -/
def rowSizeBoxCostAt (maxLength : ℕ) (levelRatio : ℝ) : ℝ :=
  log ((maxLength : ℝ) + 1) + log levelRatio

/-- The slack cost over `m` lifts and `f` places counts a short row of at most
`shortBound` boxes and `halfGap ^ 2` boxes for each of `finalRank` rows. -/
def rowSizeSlackAt (m f shortBound finalRank halfGap : ℕ) (boxCost : ℝ) : ℝ :=
  m * (f * (boxCost * (shortBound + finalRank * (halfGap : ℝ) ^ 2)))

/-- For `0 < k ≤ n`, the first row costs `jetCost (long + short)`, the following
`k - 1` rows cost `jetCost short` each, and `allowance` boxes are counted for each row. -/
lemma sum_rowMainLengthCost (n k long short : ℕ) (jetCost : ℕ → ℝ) (boxCost allowance : ℝ)
    (h_zero : jetCost 0 = 0) (hk : 0 < k) (hkn : k ≤ n) :
    ∑ i ∈ range n, (jetCost (rowMainLengthAt k long short i) + boxCost * allowance) =
      jetCost (long + short) + (k - 1) * jetCost short + boxCost * (n * allowance) := by
  have h_length (i : ℕ) : rowMainLengthAt k long short i =
      if i = 0 then long + short else if i < k then short else 0 := by
    obtain rfl | hi := i.eq_zero_or_pos
    · simp [rowMainLengthAt, hk]
    · simp [rowMainLengthAt, hi.ne']
  have hn : 0 < n := hk.trans_le hkn
  have h_main : ∑ i ∈ range n, jetCost (rowMainLengthAt k long short i) =
      jetCost (long + short) + (k - 1) * jetCost short := by
    simp [h_length, apply_ite jetCost, h_zero, sum_ite, filter_eq', filter_ne',
      ← Nat.Ico_zero_eq_range, hn, hk, hkn]
  rw [sum_add_distrib, h_main]
  simp
  ring

end ThetaLift
