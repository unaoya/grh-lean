module

public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
import Mathlib.Tactic.Ring

/-!
# The residue-matrix coefficient bound for a seesaw chain

## Relation to the literature

Source: new.
-/

open AutomorphicForm ThetaLift

@[expose] public section

/-- The two powers of the residue matrix count combine to three times the chain length. -/
lemma seesawChainCoeffBound_residueMatrixCardBound
    (M f n m varrho : ℕ) (hm : m = 2 * varrho + 2) :
    seesawChainCoeffBound (residueMatrixCardBound M f n) m varrho =
      (M : ℝ) ^ (3 * f * m * n ^ 2) := by
  rw [seesawChainCoeffBound, residueMatrixCardBound, ← hm]
  push_cast
  ring
