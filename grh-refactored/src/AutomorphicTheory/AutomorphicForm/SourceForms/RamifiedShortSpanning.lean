module

public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-! # Short spanning bounds for ramified forms -/

open NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm

open NumberField

/-- The short-basis bound `4 ^ s * shortBasisConst E n d ^ (6 * M)` at modulus `d`.
The explicit formula remains reducible when rewriting the number `s` of ramifying differences. -/
abbrev ramifiedShortSpanningBound (E n : Type*) [Field E] [NumberField E] [Fintype n]
    (d s M : ℕ) : ℝ :=
  4 ^ s * (Space.shortBasisConst E n d : ℝ) ^ (6 * M)

/-- The short-basis bound, with the factor for ramifying differences, is positive
in positive rank and at positive modulus. -/
lemma ramifiedShortSpanningBound_pos {E n : Type*} [Field E] [NumberField E] [Fintype n]
    {d : ℕ} (hd : 0 < d) (h_rank : 0 < Fintype.card n) (s M : ℕ) :
    0 < ramifiedShortSpanningBound E n d s M := by
  have hf : 0 < Core.numInfPlaces E := Fintype.card_pos
  unfold ramifiedShortSpanningBound Space.shortBasisConst
  positivity

end AutomorphicForm

end
