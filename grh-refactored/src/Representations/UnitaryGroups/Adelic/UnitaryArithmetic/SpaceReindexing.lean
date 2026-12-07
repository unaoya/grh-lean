module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

/-!
# Reindexing of signed unitary spaces

For an equivalence `e : n ≃ m`, `T.IsReindexOf S e` records the sign equality
`s ∘ e.symm = t` and the equality `T = S.reindex e he` for that sign identification `he`.

## Relation to the literature

Source: undetermined.
-/

open NumberFields

@[expose] public section

namespace UnitaryGroups.Space

variable {E n m : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {t : m → ℤˣ}

/-- `T.IsReindexOf S e` means that `e` identifies the signs and `T` is the
reindexing of `S` along `e`. -/
structure IsReindexOf (T : Space E m t) (S : Space E n s) (e : n ≃ m) : Prop where
  /-- The signs of the two spaces agree under the index equivalence. -/
  signs_comp_symm : s ∘ e.symm = t
  /-- The target space is the source space with its indices relabelled. -/
  eq_reindex : T = S.reindex e signs_comp_symm

/-- `T.IsReindexOf S e` is equivalent to the existence of a sign identification
with `T = S.reindex e he`. -/
lemma isReindexOf_iff {T : Space E m t} {S : Space E n s} {e : n ≃ m} :
    T.IsReindexOf S e ↔ ∃ he : s ∘ e.symm = t, T = S.reindex e he :=
  ⟨fun h ↦ ⟨h.signs_comp_symm, h.eq_reindex⟩, fun ⟨he, hT⟩ ↦ ⟨he, hT⟩⟩

/-- `S.reindex e he` is a reindexing of `S` along `e`. -/
lemma isReindexOf_reindex (S : Space E n s) (e : n ≃ m) (he : s ∘ e.symm = t) :
    (S.reindex e he).IsReindexOf S e :=
  ⟨he, rfl⟩

end UnitaryGroups.Space
