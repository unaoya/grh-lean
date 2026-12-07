module

public import AutomorphicTheory.Weil.DualPair.LevelModulus

/-! # The level modulus of chosen and twisting places -/

open AutomorphicForm NumberFields UnitaryGroups Weil.Rows

@[expose] public section

namespace ThetaLift

/-- The chosen places and the support of the twist define the modulus of the residue characters. -/
noncomputable abbrev twistLevelModulus {E I : Type} [Field E] [CMType E] [Fintype I]
    (chosen : I → FinPlace E) (Q : Finset (FinPlace E))
    (apart : IsConjApart (Sum.elim chosen (Subtype.val : Q → FinPlace E)))
    (e : ℕ) : Modulus E :=
  (LevelPlaces.ofFamilyAndFinset chosen Q apart).levelModulus e

end ThetaLift

end
