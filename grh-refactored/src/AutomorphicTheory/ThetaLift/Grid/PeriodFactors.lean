module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import AutomorphicTheory.ThetaLift.Grid.Paths
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic

/-!
# Factors for the first-path integral, the last-path period, and the lower-chain pairing

The level comparison and the restriction coefficient determine the factor in the first-path
integral. The lower-chain pairing also uses the terminal Weyl dimension and the scalar of the
reference twist. Along the last path, the lift coefficients use edge vacuum normalizations
and the endpoint levels. The path period denominator combines the pairing denominator with the
product of the denominators for the lifts.

## Relation to the literature
Source: known.
-/

open Fintype Finset Matrix NumberFields SchurModule

@[expose] public section


open Exchange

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

/-- The pairing denominator together with the denominators of the lifts on every edge of
the two halves of a grid path. -/
def gridPathPeriodDenominator {m : ℕ} (Γ : TwoGridPath m) (pairingDenominator : ℕ)
    (edgeDenominator : GridNode × GridNode → ℕ) : ℕ :=
  pairingDenominator * ∏ e ∈ Γ.edges, edgeDenominator e

/-- A common lift denominator along the last path contributes one power for each of the two
rows, each of length `m`. -/
lemma gridPathPeriodDenominator_last_const (m pairingDenominator edgeDenominator : ℕ) :
    gridPathPeriodDenominator (TwoGridPath.last m) pairingDenominator (fun _ ↦ edgeDenominator) =
      pairingDenominator * (edgeDenominator ^ m * edgeDenominator ^ m) := by
  rw [gridPathPeriodDenominator, TwoGridPath.prod_edges_last, Fintype.prod_bool]
  simp only [Finset.prod_const, card_range]

end ThetaLift
