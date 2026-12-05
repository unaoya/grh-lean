module

public import NumberTheory.NumberFields.Adelic.Hecke.Basic

/-!
# Cardinality of double cosets under change of subgroup

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace NumberFields

/-- Enlarging the right subgroup can only decrease the number of double cosets, provided the
double cosets for the smaller subgroup form a finite set. -/
lemma card_doubleCosets_le_of_le
    {G : Type*} [Group G] (Γ : Subgroup G) {K₁ K₂ : Subgroup G}
    [Finite (DoubleCosets Γ K₁)] (hK : K₁ ≤ K₂) :
    Nat.card (DoubleCosets Γ K₂) ≤ Nat.card (DoubleCosets Γ K₁) := by
  let f : DoubleCosets Γ K₁ → DoubleCosets Γ K₂ :=
    Quotient.lift (DoubleCoset.mk Γ K₂) fun _ _ hab ↦ by
      obtain ⟨l, hl, r, hr, h⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.eq.mpr ⟨l, hl, r, hK hr, h⟩
  exact Nat.card_le_card_of_surjective f (Quotient.ind fun g ↦ ⟨DoubleCoset.mk Γ K₁ g, rfl⟩)

end NumberFields
