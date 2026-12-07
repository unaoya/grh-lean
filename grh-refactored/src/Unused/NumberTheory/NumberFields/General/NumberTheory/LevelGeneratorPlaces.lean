module

public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import NumberTheory.NumberFields.General.NumberTheory.FinitePlaces

section LevelGeneratorPlaces

open NumberFields

@[expose] public section

namespace NumberFields.FinPlace

open NumberField Ideal

variable {E : Type*} [Field E] [NumberField E]

/-- Only finitely many places divide a nonzero integer and lie above `p`. -/
theorem finite_abovePrimeDividing (π : 𝓞 E) (hπ : π ≠ 0) (p : ℕ) :
    Finite (AbovePrimeDividing π p) := by
  have h_places : {w : FinPlace E | w.Divides π}.Finite := by
    simpa only [Divides, dvd_span_singleton] using
      Ideal.finite_factors (Ideal.span_singleton_eq_bot.ne.mpr hπ)
  exact (h_places.sep _).to_subtype

end NumberFields.FinPlace
end

end LevelGeneratorPlaces
