module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms

/-!
# Combining a family of places with a finite set

The two parts give an injective family with no conjugate pair if each part has that property and
the second part avoids both the first family and its conjugates.

## Relation to the literature
Source: known.
-/

open Function NumberField NumberFields

@[expose] public section


namespace UnitaryGroups.IsConjApart

/-- Adjoin a finite set of places that avoids the given family and its conjugates. -/
lemma sumElim_finset {E I : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : I → FinPlace E) (Q : Finset (FinPlace E)) (hw : IsConjApart w)
    (hQ : ∀ q ∈ Q, star q ∉ Q)
    (h_avoid : ∀ i, w i ∉ Q ∧ star (w i) ∉ Q) :
    IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E)) where
  injective := hw.injective.sumElim Subtype.val_injective fun i q h ↦
    (h_avoid i).1 (by simpa only [h] using q.property)
  star_ne := by
    rintro (i | q) (j | r)
    · exact hw.star_ne i j
    · intro h
      change star (w i) = (r : FinPlace E) at h
      exact (h_avoid i).2 (by simpa only [h] using r.property)
    · intro h
      change star (q : FinPlace E) = w j at h
      apply (h_avoid j).2
      rw [← h, star_star]
      exact q.property
    · intro h
      change star (q : FinPlace E) = (r : FinPlace E) at h
      exact hQ q q.property (by simpa only [h] using r.property)

end UnitaryGroups.IsConjApart

end
