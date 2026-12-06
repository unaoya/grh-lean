module

public import Foundations.LinearAlgebra.Speed

/-! # The blocks present at a grid node -/

open MatrixAlgebra

@[expose] public section


namespace AdmissibleData
end AdmissibleData

namespace DiscreteSeries
end DiscreteSeries
namespace DiscreteSeries
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData

open Finset

/-- The centres whose blocks are present at the node `(i, j)` with offset `o`: the up centres
`l < i` and the down centres `o ≤ l < o + j`. -/
def _root_.AdmissibleData.gridBlocks (o i j : ℕ) : Finset (ℕ ⊕ ℕ) := (range i).disjSum (Ico o (o + j))

/-- The step from `(i, j)` to `(i + 1, j)` adds the up centre `i`. -/
lemma _root_.AdmissibleData.gridBlocks_succ_left (o i j : ℕ) :
    gridBlocks o (i + 1) j = insert (.inl i) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

/-- The step from `(i, j)` to `(i, j + 1)` adds the down centre `j + o`. -/
lemma _root_.AdmissibleData.gridBlocks_succ_right (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr (j + o)) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

/-- The node `(i, j + 1)` with offset `o` has the centres of the node `(i, j)` with offset `o + 1`
and the down centre `o`. -/
lemma _root_.AdmissibleData.gridBlocks_succ_right_eq_insert_first (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr o) (gridBlocks (o + 1) i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

end
end DiscreteSeries
namespace DiscreteSeries
end DiscreteSeries
