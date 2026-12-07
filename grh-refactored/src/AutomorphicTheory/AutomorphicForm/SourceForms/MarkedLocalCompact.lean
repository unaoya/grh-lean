module

public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces

/-!
# Split local compacts at marked places

## Relation to the literature

Source: new.
-/

open AutomorphicForm NumberField NumberFields UnitaryGroups

public section

namespace NumberFields.IsConjugateDisjointImage

/-- Each mark induced above a prime coprime to the two level norms is split and
its maximal compact is contained in the last-row congruence level. -/
lemma isSplit_and_maxCompactAt_le
    {A E I ι : Type} [Field E] [NumberField E] [IsCMField E]
    [Fintype I] [DecidableEq I] [DecidableEq (FinPlace E)]
    {p M N : ℕ} [Fact p.Prime] {u : ι → FinPlace E} {α β : 𝓞 E}
    {places : Finset A} {marks : Finset (FinPlace E)} {induce : A → FinPlace E}
    (h_mark : IsConjugateDisjointImage marks places induce)
    (h_above : ∀ v ∈ places, (p : 𝓞 E) ∈ (induce v).asIdeal)
    (hα : α * star α = (M : 𝓞 E)) (hβ : β * star β = (N : 𝓞 E))
    (h_chosen : ∀ j, α ∈ (u j).asIdeal) (h_not : ¬p ∣ M * N)
    {J : Subgroup (Gf E (I ⊕ Unit))}
    (h_level : lastRowCongruenceLevel (levelOf u ⊥) β ≤ J)
    {v : FinPlace E} (hv : v ∈ marks) :
    v.IsSplit ∧ maxCompactAt (I ⊕ Unit) v ≤ J := by
  have hpv : (p : 𝓞 E) ∈ v.asIdeal := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (h_mark.subset_image hv)
    exact h_above w hw
  exact ⟨FinPlace.isSplit_of_mem_of_star_notMem hv (h_mark.star_notMem v hv),
    maxCompactAt_le_of_prime_not_dvd_congruenceNorms hα hβ h_chosen h_not hpv h_level⟩

end NumberFields.IsConjugateDisjointImage

end
