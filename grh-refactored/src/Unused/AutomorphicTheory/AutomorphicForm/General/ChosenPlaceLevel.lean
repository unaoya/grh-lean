module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ClassStabilisers
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Mathlib.NumberTheory.MulChar.Basic

section ChosenPlaceLevel

open Matrix MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace AutomorphicForm

/-- The integral adelic group normalizes the kernel of reduction at the given places. -/
lemma stdLevel_le_normalizer_levelOf_bot {E n I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (w : I → FinPlace E) :
    stdLevel E n ≤ Subgroup.normalizer (levelOf (n := n) w ⊥ : Set (Gf E n)) := by
  intro g hg
  let R := stdLevel.reduceFamily (n := n) w
  have h_ker : (⊥ : Subgroup _).comap R = R.ker := rfl
  rw [levelOf, h_ker]
  exact Subgroup.le_normalizer_map (stdLevel E n).subtype
    (Subgroup.mem_map.2 ⟨⟨g, hg⟩, by simp [Subgroup.normalizer_eq_top], rfl⟩)

end AutomorphicForm

end

end ChosenPlaceLevel
