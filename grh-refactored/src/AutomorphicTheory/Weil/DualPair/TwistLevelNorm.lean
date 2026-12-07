module

public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists

/-! # Norm of the twisting part of a level -/

open ClassField NumberFields UnitaryGroups

@[expose] public section

namespace AutomorphicForm.LevelPlaces

variable {E : Type} [Field E] [CMType E]

/-- The absolute ideal norm of the twisting part of `L`'s level modulus. -/
noncomputable abbrev twistNorm (L : LevelPlaces E) : ℕ :=
  (L.levelModulus 0).ideal.absNorm

/-- The norm of the twisting part is the product of the residue field sizes of its places. -/
theorem twistNorm_eq_prod (L : LevelPlaces E) :
    L.twistNorm = ∏ i : L.TwistIndex, (L.twistPlace i).q := by
  simp [twistNorm, levelModulus, map_prod]

end AutomorphicForm.LevelPlaces

end
