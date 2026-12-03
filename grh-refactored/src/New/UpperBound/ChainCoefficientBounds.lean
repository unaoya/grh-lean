module

public import New.Setting.Sizes.LiftIndices

/-!
# Bounds for the coefficients of the seesaw chain

These bounds use the number of residue matrices at the level and the length of the tower.

## Relation to the literature

Source: new.
-/

open CyclotomicTower

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} {D : Data P}

/-- The natural number `M ^ (f n²)`, with `M = p₀ p₁`, `f` the number of infinite places of `E` and
`n = n_m` the rank `D.n D.m`.
The former name `residueMatrixCount` referred to counting matrices after reduction modulo the level. -/
def residueMatrixCardBound : ℕ := D.M ^ (D.f * D.n D.m ^ 2)

/-- The coefficient bound after rescaling the seesaw combination to denominator one.
For `B = D.residueMatrixCardBound` it is `B ^ (2 * D.m) * B ^ (2 * D.ϱ + 2)`. -/
def seesawChainCoeffBound (D : Data P) : ℝ :=
  (D.residueMatrixCardBound ^ (2 * D.m) : ℕ) * D.residueMatrixCardBound ^ (2 * D.ϱ + 2)

end New.Data
