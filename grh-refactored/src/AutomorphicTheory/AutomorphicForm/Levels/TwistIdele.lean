module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import AutomorphicTheory.Weil.DualPair.TwistLevelModulus

/-! # The finite idele of a twist support -/

open NumberFields UnitaryGroups

@[expose] public section

namespace AutomorphicForm.LevelPlaces

/-- Divide the generator of the combined modulus by the generator at the chosen places. -/
noncomputable def generatorDivChosen {E I : Type} [Field E] [CMType E] [Fintype I]
    (chosen : I → FinPlace E) (Q : Finset (FinPlace E))
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : Q → FinPlace E)))
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    (h_star : ∀ w : FinPlace E, a ∈ w.asIdeal → a ∉ (star w).asIdeal) : (𝔸f E)ˣ :=
  (ThetaLift.twistLevelModulus chosen Q h_apart 1).generator / NumberFields.generatorIdele a ha h_star

end AutomorphicForm.LevelPlaces

end
