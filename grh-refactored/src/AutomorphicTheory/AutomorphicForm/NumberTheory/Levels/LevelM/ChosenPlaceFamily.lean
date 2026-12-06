module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaces

/-!
# Finite families of places above a prime

## Relation to the literature

Source: undetermined.
-/

open NumberField NumberFields

@[expose] public section


namespace NumberFields.FinPlace

/-- Only finitely many places can divide both an integer and a rational prime. -/
noncomputable instance instFintypeAbovePrimeDividing
    {E : Type*} [Field E] [NumberField E] (π : 𝓞 E) (p : ℕ) [Fact p.Prime] :
    Fintype (AbovePrimeDividing π p) := by
  have hp : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h_places := finite_divisors hp
  have h_both : {w : FinPlace E | w.Divides π ∧ w.Divides (p : 𝓞 E)}.Finite :=
    h_places.subset fun _ hw ↦ hw.2
  exact h_both.fintype

end NumberFields.FinPlace

end
