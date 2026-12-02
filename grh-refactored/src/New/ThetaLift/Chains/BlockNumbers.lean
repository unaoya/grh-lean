module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import New.YoungDiagram.LiftIndicesAndLabels

/-! # Numbering the blocks of an iterated sum -/

@[expose] public section

open New Fin
open scoped Matrix

/-- The number, from 0 to j, of the block containing an index: 0 on R and l on the l-th copy of
T. -/
def New.blockNumber {R T : Type} : ∀ j : ℕ, BlockIndex R T j → Fin (j + 1)
  | 0 => 0
  | j + 1 => castSucc ∘ blockNumber j ⊕ᵥ fun _ ↦ last (j + 1)

/-- An index has block number 0 if and only if it lies in the image of the first block R. -/
lemma New.blockNumber_eq_zero_iff {R T : Type} (j : ℕ) :
    ∀ i : BlockIndex R T j, blockNumber j i = 0 ↔ i ∈ Set.range (BlockIndex.firstBlock j) := by
  induction j with
  | zero => tauto
  | succ j ih =>
    -- `BlockIndex.firstBlock (j + 1)` is `Sum.inl` after `BlockIndex.firstBlock j`.
    change ∀ i : BlockIndex R T (j + 1),
      blockNumber (j + 1) i = 0 ↔ ∃ r : R, Sum.inl (BlockIndex.firstBlock j r) = i
    simpa!
