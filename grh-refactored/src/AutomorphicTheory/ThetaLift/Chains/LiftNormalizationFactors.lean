module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic

/-!
# Level factors and normalizations of theta lifts

A ratio of residue-ring cardinalities controls the level comparison for an index type
`ι`. Products of these factors normalize chains. The finite pairing factor also uses
the branching scalar, the two lift coefficients, and the endpoint subgroup indices.

The vacuum contribution at a step is determined by `card (target × source)`.
The cumulative coefficient divides each harmonic coefficient by the vacuum
contribution and the index of the level at the end of that step.

## Relation to the literature

Source: undetermined.
-/

open Fintype Finset Matrix NumberFields SchurModule

@[expose] public section

noncomputable section

namespace ThetaLift

/-- The ratio `card triangle.ResidueRing / card grid.ResidueRing` in `ℂ`
is raised to `(card ι) ^ 2`, the number of entries of a square matrix
indexed by `ι`. -/
noncomputable def triangleLevelFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (ι : Type) [Fintype ι] : ℂ :=
  ((card triangle.ResidueRing : ℂ) / card grid.ResidueRing) ^ card ι ^ 2

/-- Take the product of `triangleLevelFactor triangle grid (ι i)` over `i < m`. -/
noncomputable def firstPathLevelFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (m : ℕ) (ι : ℕ → Type)
    [∀ i, Fintype (ι i)] : ℂ :=
  ∏ i ∈ range m, triangleLevelFactor triangle grid (ι i)

/-- Multiply the chain's residue-level factor `firstPathLevelFactor triangle grid m ι`
by the period coefficient `β`. -/
noncomputable def firstPathIntegralFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (m : ℕ) (ι : ℕ → Type)
    [∀ i, Fintype (ι i)] (β : ℂ) : ℂ :=
  firstPathLevelFactor triangle grid m ι * β

/-- Multiply `integralFactor` by the Weyl dimension `card (WeylIndex n κ)`
and divide by `baseScalar`. -/
noncomputable def lowerChainPairingFactor {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (n : Type) [Fintype n] [DecidableEq n] (κ : Φ → ℕ → ℕ)
    (integralFactor : ℂ) (baseScalar : ℂˣ) : ℂ :=
  card (WeylIndex n κ) * integralFactor / baseScalar

/-- Multiply `periodFactor` by the product of `liftCoeff z` for `z : Bool`,
the index ratio `finishLevel.index / startLevel.index` in `ℂ`, and the
residue-level factor `triangleLevelFactor triangle grid target`. -/
noncomputable def lastPathProportionalFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (target : Type) [Fintype target]
    {start finish : Type} [Fintype start] [DecidableEq start] [Fintype finish] [DecidableEq finish]
    (startLevel : Subgroup (GL start grid.ResidueRing))
    (finishLevel : Subgroup (GL finish grid.ResidueRing))
    (periodFactor : ℂ) (liftCoeff : Bool → ℂ) : ℂ :=
  periodFactor * (∏ z : Bool, liftCoeff z) * (finishLevel.index : ℂ) / startLevel.index *
    triangleLevelFactor triangle grid target

/-- The vacuum contribution is `vacuum ^ card (target × source)`. -/
noncomputable def edgeVacuumScale (vacuum : ℂ) (source target : Type)
    [Fintype source] [Fintype target] : ℂ :=
  vacuum ^ card (target × source)

/-- The coefficient starts at `1`. At step `j`, multiply by `harmonicCoeff j`
and divide by `edgeVacuumScale vacuum (ι j) (ι (j + 1))` and
`(level (j + 1)).index`. -/
noncomputable def lastPathLiftCoeff {R : Type} [CommRing R]
    (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (vacuum : ℂ) (harmonicCoeff : ℕ → ℂ) (level : ∀ j, Subgroup (GL (ι j) R)) : ℕ → ℂ
  | 0 => 1
  | j + 1 => harmonicCoeff j * lastPathLiftCoeff ι vacuum harmonicCoeff level j /
      edgeVacuumScale vacuum (ι j) (ι (j + 1)) / (level (j + 1)).index

/-- The first factor clears the vacuum denominator at the residue level.
The second factor uses the box bound `natB * rowRank ^ 4` for the Schur module. -/
def liftDenominator (M natB infinitePlaces columnRank d rowRank : ℕ) : ℕ :=
  (M ^ natB) ^ (2 * infinitePlaces * (2 * columnRank * (2 * columnRank))) *
    (M ^ natB * d) ^ (natB * rowRank ^ 4)

end ThetaLift

end
