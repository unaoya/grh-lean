module

public import AutomorphicTheory.AutomorphicForm.General.ParabolicLevels
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Block triangular levels and characters of the lower chain

The block constraints and determinant character are available in the general theory
of levels.
-/

@[expose] public section

namespace New

export AutomorphicForm (blockParabolicResidueLevel mem_parabolic_of_mem_blockParabolicResidueLevel
  blockDiagonalDetChar blockDiagonalDetChar_apply)

end New

end
