module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms

/-!
# Levels of families of forms on standard spaces

At each member of the family, the algebraic form associated with the given automorphic form
belongs to the level space for its specified subgroup.

## Relation to the literature
Source: known.
-/

open DiscreteSeries NumberField NumberFields UnitaryGroups

@[expose] public section


namespace AutomorphicForm

section
variable {I E : Type} [Field E] [CMType E] {n : I → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {s : (i : I) → n i → ℤˣ}
  {κ : I → InfinitePlace E → ℕ → ℕ} {e : I → InfinitePlace E → ℤ}
  {l : (i : I) → InfinitePlace E → n i → ℤ}

/-- The family of forms has the given levels in the algebraic model. -/
def HasAlgebraicLevels (V : (i : I) → Space E (n i) (s i)) [∀ i, (V i).IsStd]
    (h : ∀ i, IsHCParam (κ i) (e i) (l i)) (K : ∀ i, Subgroup (Gf E (n i)))
    (y : ∀ i, (V i).Form (FormKernel.ofWeight (s := s i) (κ i) (e i) (h i))) : Prop :=
  ∀ i, (V i).toAlgForm (h i) (y i) ∈ levelSpace (algFormRep (κ i) (e i)) (K i)

lemma hasAlgebraicLevels_iff (V : (i : I) → Space E (n i) (s i)) [∀ i, (V i).IsStd]
    (h : ∀ i, IsHCParam (κ i) (e i) (l i)) (K : ∀ i, Subgroup (Gf E (n i)))
    (y : ∀ i, (V i).Form (FormKernel.ofWeight (s := s i) (κ i) (e i) (h i))) :
    HasAlgebraicLevels V h K y ↔
      ∀ i, (V i).toAlgForm (h i) (y i) ∈ levelSpace (algFormRep (κ i) (e i)) (K i) :=
  Iff.rfl

end
end AutomorphicForm

end
