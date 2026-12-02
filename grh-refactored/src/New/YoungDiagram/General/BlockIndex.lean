module

public import Lib.Speed

/-! # Indices for repeated blocks -/

@[expose] public section

namespace New

open Fintype

universe u v

variable {S T : Type u} {α : Type v}

/-! ### A block followed by j equal blocks -/

/-- The disjoint union of S and j copies of T, the index type of Y_j. -/
@[instance_reducible]
def BlockIndex (S T : Type u) : ℕ → Type u
  | 0 => S
  | j + 1 => BlockIndex S T j ⊕ T

/-- The inclusion of the first block S into the union of S and j copies of T. -/
def BlockIndex.firstBlock : ∀ j : ℕ, S ↪ BlockIndex S T j
  | 0 => Function.Embedding.refl S
  | j + 1 => (firstBlock j).trans Function.Embedding.inl

/-- The numbering of the initial block by `ν` and of the following blocks by their positions. -/
def BlockIndex.equivSum (ν : S ≃ α) : (j : ℕ) → BlockIndex S T j ≃ α ⊕ Fin j × T
  | 0 => ν.trans (Equiv.sumEmpty α (Fin 0 × T)).symm
  | j + 1 =>
    -- The last copy of `T` becomes the block with the number `j`.
    let split_last : (Fin j × T) ⊕ T ≃ Fin (j + 1) × T :=
      calc (Fin j × T) ⊕ T ≃ (Fin j × T) ⊕ (Fin 1 × T) :=
            Equiv.sumCongr (.refl _) (Equiv.uniqueProd T (Fin 1)).symm
        _ ≃ (Fin j ⊕ Fin 1) × T := (Equiv.sumProdDistrib (Fin j) (Fin 1) T).symm
        _ ≃ Fin (j + 1) × T := finSumFinEquiv.prodCongr (.refl T)
    calc BlockIndex S T j ⊕ T ≃ (α ⊕ Fin j × T) ⊕ T := (equivSum ν j).sumCongr (.refl T)
      _ ≃ α ⊕ (Fin j × T) ⊕ T := Equiv.sumAssoc α (Fin j × T) T
      _ ≃ α ⊕ Fin (j + 1) × T := Equiv.sumCongr (.refl α) split_last

variable [Fintype S] [Fintype T]

/-- The index type `BlockIndex S T j` is finite. -/
instance instFintypeBlockIndex : ∀ j : ℕ, Fintype (BlockIndex S T j)
  | 0 => ‹Fintype S›
  | j + 1 => @instFintypeSum (BlockIndex S T j) T (instFintypeBlockIndex j) ‹Fintype T›

/-- Equality in `BlockIndex S T j` is decidable if it is in `S` and `T`, by recursion on `j`. -/
instance decEqBlockIndex [DecidableEq S] [DecidableEq T] :
    ∀ j : ℕ, DecidableEq (BlockIndex S T j)
  | 0 => ‹DecidableEq S›
  | j + 1 => @instDecidableEqSum (BlockIndex S T j) T (decEqBlockIndex j) ‹DecidableEq T›

/-- The union of `S` and `j` copies of `T` has `|S| + j |T|` elements. -/
@[simp]
lemma BlockIndex.card {S T : Type u} [Fintype S] [Fintype T] (j : ℕ) :
    card (BlockIndex S T j) = card S + j * card T := by
  simp [card_congr (equivSum (.refl S) j)]

end New
