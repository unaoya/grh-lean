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

/-- Only finitely many places divide a nonzero integer and lie above `p`. -/
theorem finite_abovePrimeDividing (π : 𝓞 E) (hπ : π ≠ 0) (p : ℕ) :
    Finite (AbovePrimeDividing π p) := by
  have h_places : {w : FinPlace E | w.Divides π}.Finite := by
    simpa only [Divides, dvd_span_singleton] using
      Ideal.finite_factors (Ideal.span_singleton_eq_bot.ne.mpr hπ)
  exact (h_places.sep _).to_subtype

end NumberFields.FinPlace
