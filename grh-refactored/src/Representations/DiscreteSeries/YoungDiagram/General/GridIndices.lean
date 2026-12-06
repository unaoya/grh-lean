module

public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex

/-!
# Basis indices of grid nodes

The two grids adjoin blocks of lengths `t + z.toNat` and `t - z.toNat` to a finite base.
Their index types have successive numberings induced from a numbering of that base.

## Relation to the literature

Source: undetermined.
-/

open DiscreteSeries MatrixAlgebra

@[expose] public section


namespace DiscreteSeries

open Fintype

/-- The node `(i, j)` starts with `I` and `z.toNat` extra points, then has `i`
blocks of length `t + z.toNat` and `j` of length `t - z.toNat`. -/
abbrev GridNodeIndex (I : Type) (t : ℕ) (z : Bool) (i j : ℕ) : Type :=
  BlockIndex (BlockIndex (BlockIndex I Unit z.toNat) (Fin (t + z.toNat)) i)
    (Fin (t - z.toNat)) j

/-- Number the base in its given order, with number `r` for the extra point when
`z = true`. -/
def gridBaseNumber {I : Type} {r : ℕ} (number : I ≃ Fin r) :
    ∀ z : Bool, BlockIndex I Unit z.toNat ≃ Fin (r + z.toNat)
  | false => number
  | true => (number.sumCongr finOneEquiv.symm).trans finSumFinEquiv

/-- Split the node into numbered base indices and the positions in the `i` horizontal
and `j` vertical blocks. -/
def gridBlockEquivAt {I : Type} {r : ℕ} (number : I ≃ Fin r) (t : ℕ) (z : Bool)
    (i j : ℕ) : GridNodeIndex I t z i j ≃
      (Fin (r + z.toNat) ⊕ Fin i × Fin (t + z.toNat)) ⊕ Fin j × Fin (t - z.toNat) :=
  BlockIndex.equivSum (BlockIndex.equivSum (gridBaseNumber number z) i) j

/-- Number the node in order from the base through the horizontal and vertical blocks,
with each block in increasing order of its positions. -/
def gridIndexNumberAt {I : Type} {r : ℕ} (number : I ≃ Fin r) (t : ℕ) (z : Bool)
    (i j : ℕ) : GridNodeIndex I t z i j ≃
      Fin (r + z.toNat + i * (t + z.toNat) + j * (t - z.toNat)) :=
  (gridBlockEquivAt number t z i j).trans <|
    ((((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr
      finProdFinEquiv).trans finSumFinEquiv

/-- The node has `card I + z.toNat + i * (t + z.toNat) + j * (t - z.toNat)` indices. -/
lemma card_gridNodeIndex {I : Type} [Fintype I] (t : ℕ) (z : Bool) (i j : ℕ) :
    card (GridNodeIndex I t z i j) =
      card I + z.toNat + i * (t + z.toNat) + j * (t - z.toNat) := by
  simp [GridNodeIndex]

end DiscreteSeries
