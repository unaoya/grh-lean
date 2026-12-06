module

public import AutomorphicTheory.AutomorphicForm.General.ParabolicLevels
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-!
# Block triangular levels and characters of the lower chain

The block constraints and determinant character are available in the general theory
of levels.
-/

open NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

/-- The level with identity reduction at the chosen places and block upper triangular reduction at
the twist places. The previous name `AdmissibleData.lastLevel` referred to the terminal level of the
lower theta chain. -/
abbrev blockParabolicLevel {E n I J B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B]
    (w : I ⊕ J → FinPlace E) (block : n → B) : Subgroup (Gf E n) :=
  levelOf w (blockParabolicResidueLevel w block)

end AutomorphicForm

end
