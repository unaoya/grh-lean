module

public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders

/-! # The finite places of the exchange level modulus -/

open NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm.LevelPlaces

open NumberField Sum

/-- The finite places of the level modulus are those dividing the chosen generator
together with the twist places. -/
lemma places_levelModulus_ofAbovePrimeDividing
    {E : Type} [Field E] [CMType E] {a : RingOfIntegers E} {p : Fin 2 → ℕ}
    [∀ i, Fintype (FinPlace.AbovePrimeDividing a (p i))]
    (h_norm : a * star a = (p 0 * p 1 : ℕ))
    (Q : Finset (FinPlace E))
    (apart : IsConjApart (Sum.elim (FinPlace.ofAbovePrimeDividing a p) (Subtype.val : ↥Q → FinPlace E)))
    {c : ℕ} [NeZero c] :
    ((ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing a p) Q apart).levelModulus c).places =
      {w : FinPlace E | a ∈ w.asIdeal} ∪ Q := by
  simp [Weil.Rows.places_levelModulus, ofFamilyAndFinset, FinPlace.range_ofAbovePrimeDividing h_norm]

end AutomorphicForm.LevelPlaces

end
