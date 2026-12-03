module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeValueNormRatios
public import New.NumberTheory.Twists.CriticalPairs

/-!
# Algebraic ratio of critical pairs

The fixed normalized algebraic ratio attached to a critical pair.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

/-!
## The ratio of twisted to untwisted Hecke L-values of a pair

`ClassField.AutChar.L S` omits the Euler factors at `S` and its conjugate. The inverse in the denominator
does not change the L-value (`New.Data.CriticalPair.L_inv`).
-/

section LValueRatio

variable {P : Parameters} {D : Data P}

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s` (by default `1`), the ratio
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. Both L-functions omit the Euler factors at
the chosen places and their conjugates. The numerator also omits those at the places `Q` of `ϑ` and
their conjugates. -/
noncomputable def CriticalPair.ratio (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ := 1) : ℂ :=
  (p.character.lValueNormRatio (ϑ.toAutChar ^ (s : ℤ))
    {w : FinPlace D.E | D.IsChosen w} ϑ.Q p.z : ℂ)

end LValueRatio

end New.Data
