module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.SpaceReindexing
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

section SpaceReindexing

open NumberFields

@[expose] public section

namespace UnitaryGroups.Space

variable {E n m : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {t : m → ℤˣ}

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
end

end SpaceReindexing
