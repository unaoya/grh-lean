module

public import NumberTheory.NumberFields.General.NumberTheory.FinitePlaces

/-!
# Finite places dividing an integer above a rational prime

## Relation to the literature

Source: undetermined.
-/

open NumberFields

@[expose] public section

namespace NumberFields.FinPlace

open NumberField Ideal

variable {E : Type*} [Field E] [NumberField E]

/-- The finite place `w` divides `π` when its prime ideal contains `π`. -/
abbrev Divides (w : FinPlace E) (π : 𝓞 E) : Prop :=
  π ∈ w.asIdeal

/-- The finite places dividing `π` and lying above the rational prime `p`. -/
abbrev AbovePrimeDividing (π : 𝓞 E) (p : ℕ) : Type _ :=
  {w : FinPlace E // w.Divides π ∧ w.Divides (p : 𝓞 E)}

/-- Forget the prime's index and the conditions on the place. -/
abbrev ofAbovePrimeDividing {ι : Type*} (π : 𝓞 E) (p : ι → ℕ)
    (i : Σ j, AbovePrimeDividing π (p j)) : FinPlace E :=
  i.2.val


end NumberFields.FinPlace
