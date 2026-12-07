module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic

/-!
# Level factors and normalizations of theta lifts

Normalization factors from residue levels, vacuum data, harmonic coefficients, and denominators.

## Relation to the literature

Source: undetermined.
-/

open Fintype Finset Matrix NumberFields SchurModule

@[expose] public section

noncomputable section

namespace ThetaLift

/-- The comparison factor for the residue levels on the matrices indexed by `ι`. -/
noncomputable def triangleLevelFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (ι : Type) [Fintype ι] : ℂ :=
  ((card triangle.ResidueRing : ℂ) / card grid.ResidueRing) ^ card ι ^ 2

/-- The product of the residue-level comparison factors in the first column. -/
noncomputable def firstPathLevelFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (m : ℕ) (ι : ℕ → Type)
    [∀ i, Fintype (ι i)] : ℂ :=
  ∏ i ∈ range m, triangleLevelFactor triangle grid (ι i)

/-- The integral factor of the first path combines the residue-level comparison with the
proportionality coefficient at the restriction point. -/
noncomputable def firstPathIntegralFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (m : ℕ) (ι : ℕ → Type)
    [∀ i, Fintype (ι i)] (β : ℂ) : ℂ :=
  firstPathLevelFactor triangle grid m ι * β

/-- The lower-chain pairing factor includes the terminal Weyl dimension and divides by the
nonzero scalar of the reference twist. -/
noncomputable def lowerChainPairingFactor {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (n : Type) [Fintype n] [DecidableEq n] (κ : Φ → ℕ → ℕ)
    (integralFactor : ℂ) (baseScalar : ℂˣ) : ℂ :=
  card (WeylIndex n κ) * integralFactor / baseScalar

/-- The coefficient relating the last-path period to the finite pairing sum.
It uses the evaluated branching period, the two lift coefficients, and the ratio of
the final and initial upper-grid level indices. -/
noncomputable def lastPathProportionalFactor {E : Type} [Field E] [CMType E]
    (triangle grid : Modulus E) (target : Type) [Fintype target]
    {start finish : Type} [Fintype start] [DecidableEq start] [Fintype finish] [DecidableEq finish]
    (startLevel : Subgroup (GL start grid.ResidueRing))
    (finishLevel : Subgroup (GL finish grid.ResidueRing))
    (periodFactor : ℂ) (liftCoeff : Bool → ℂ) : ℂ :=
  periodFactor * (∏ z : Bool, liftCoeff z) * (finishLevel.index : ℂ) / startLevel.index *
    triangleLevelFactor triangle grid target

/-- The vacuum normalization on the matrices between two spaces with the given basis indices. -/
noncomputable def edgeVacuumScale (vacuum : ℂ) (source target : Type)
    [Fintype source] [Fintype target] : ℂ :=
  vacuum ^ card (target × source)

/-- The cumulative algebraic lift coefficient along a path with basis indices `ι`,
normalized by the vacuum scale and the level at the end of each edge. -/
noncomputable def lastPathLiftCoeff {R : Type} [CommRing R]
    (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (vacuum : ℂ) (harmonicCoeff : ℕ → ℂ) (level : ∀ j, Subgroup (GL (ι j) R)) : ℕ → ℂ
  | 0 => 1
  | j + 1 => harmonicCoeff j * lastPathLiftCoeff ι vacuum harmonicCoeff level j /
      edgeVacuumScale vacuum (ι j) (ι (j + 1)) / (level (j + 1)).index

/-- The first power clears the vacuum denominator at the residue level for each infinite place.
The second uses the box bound `natB * rowRank ^ 4` for the Schur module. -/
def liftDenominator (M natB infinitePlaces columnRank d rowRank : ℕ) : ℕ :=
  (M ^ natB) ^ (2 * infinitePlaces * (2 * columnRank * (2 * columnRank))) *
    (M ^ natB * d) ^ (natB * rowRank ^ 4)

end ThetaLift

end
