module

public import Mathlib.Basic.Real.Basic

/-!
# Bounds for the coefficients of the seesaw chain

These bounds use the number of residue matrices at the level and the length of the tower.

## Relation to the literature

Source: new.
-/

@[expose] public section

noncomputable section

namespace AutomorphicForm

/-- A bound on the number of residue matrices at a level of modulus `M`, with `f` infinite
places and terminal rank `n`. -/
def residueMatrixCardBound (M f n : ℕ) : ℕ := M ^ (f * n ^ 2)

end AutomorphicForm

namespace ThetaLift

/-- The coefficient bound for a seesaw chain after rescaling to denominator one.
Here `B` bounds the number of residue matrices, `m` is the length of the tower,
and `varrho` is the number of hyperbolic planes. -/
def seesawChainCoeffBound (B m varrho : ℕ) : ℝ :=
  (B ^ (2 * m) : ℕ) * B ^ (2 * varrho + 2)

end ThetaLift
