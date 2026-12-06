module

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower

/-!
# Logarithmic size of a jet in the cyclotomic tower

## Main definitions and results

At level `M`, the logarithmic size of a derivative of order `j` is
`log (j !) + j * log (M / Ω_s)`.

## Notions from other files

The period parameter `Ω_s = P.bigOmega s` comes from the cyclotomic field tower.

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower Real

@[expose] public section



/-- The logarithm `log (j !) + j * log (M / P.bigOmega s)` for the derivative of order `j`. -/
noncomputable def CyclotomicTower.Parameters.jetLogSize (P : Parameters) (s M j : ℕ) : ℝ :=
  log j.factorial + j * log (M / P.bigOmega s)

end
