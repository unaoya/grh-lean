module

public import Foundations.LinearAlgebra.Speed

/-! # Indices for repeated blocks -/

open MatrixAlgebra

@[expose] public section


namespace DiscreteSeries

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

/-- The number, from 0 to j, of the block containing an index: 0 on R and l on the l-th copy of
T. -/
def blockNumber {R T : Type} : ∀ j : ℕ, BlockIndex R T j → Fin (j + 1)
  | 0 => 0
  | j + 1 => Sum.elim (Fin.castSucc ∘ blockNumber j) (fun _ ↦ Fin.last (j + 1))

/-- An index has block number 0 if and only if it lies in the image of the first block R. -/
lemma blockNumber_eq_zero_iff {R T : Type} (j : ℕ) :
    ∀ i : BlockIndex R T j, blockNumber j i = 0 ↔ i ∈ Set.range (BlockIndex.firstBlock j) := by
  induction j with
  | zero => tauto
  | succ j ih =>
    have h_first (r : R) :
        BlockIndex.firstBlock (T := T) (j + 1) r =
          Sum.inl (BlockIndex.firstBlock j r) := rfl
    intro i
    rcases i with i | i
    · calc
        _ ↔ blockNumber j i = 0 := by simp [blockNumber]
        _ ↔ _ := (ih i).trans ⟨?_, ?_⟩
      · rintro ⟨r, hr⟩
        exact ⟨r, (h_first r).trans (congrArg Sum.inl hr)⟩
      · rintro ⟨r, hr⟩
        exact ⟨r, Sum.inl.inj ((h_first r).symm.trans hr)⟩
    · simp [blockNumber, Set.mem_range, h_first]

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

end DiscreteSeries
