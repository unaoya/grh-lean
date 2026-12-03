module

public import New.NumberTheory.Levels.LevelN.Idele
public import Representations.UnitaryGroups.Weil.Periods.LatticeBounds
public import AutomorphicTheory.AutomorphicForm.General.IntegralAsCosetSum
public import AutomorphicTheory.AutomorphicForm.General.CompactSubgroupCosets
public import New.AutomorphicForm.Levels.TwistLevelContainment
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import New.ThetaLift.LowerRow.RowLiftData
public import New.UpperBound.ChainCoefficientBounds

/-!
# The outer variables: finitely many classes, with weights

Let `G_j = Gf D.E (D.Y j)` be the finite adelic unitary group of the hermitian space `Y_j` over the
CM field `D.E`. For each tame character `ϑ` the inputs are finite sets `Ω_j` of classes of `G_j`
modulo `levelY ϑ j` for `0 < j ≤ 2ϱ + 1`, with multiplicities that divide a power of
`q = ϑ.normQ`. The set `Ω_0` is the image of the chosen level. The weighted sum of a function over
`Ω_0 × ⋯ × Ω_{k-1}` is invariant under the levels `D.levelX j` and has integral coefficients away
from `q`.

Notions from other files:
* A tame character `ϑ` is an automorphic character of `U(1)` of weight `0` with a finite set `ϑ.Q`
  of places as modulus, and `ϑ.normQ` is the product of the norms of these places.
* The chosen places are the prime divisors of `D.piM`; they lie above the primes `p₀` and `p₁` of
  the data `D`.
* `stdLevel D.E (D.Y j)` is the stabiliser in `G_j` of the standard lattice, and `levelY ϑ j` its
  subgroup of elements that reduce to `1` at the chosen places and at the places of `ϑ.Q`.
* `localLevel n S` is the group of points that are integral at every place in `S`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Function Finset MulAction
noncomputable section
namespace New.Data
open Gf Seesaw IsTopologicalGroup
variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-- Since the number `D.m` of lifts equals `2 ϱ + 2`, an index `j ≤ 2 ϱ + 1` satisfies `j < D.m`. -/
lemma lt_m_of_le {j : ℕ} (hj : j ≤ 2 * D.ϱ + 1) : j < D.m := by
  rw [D.m_eq_two_mul_varrho_add_two]
  exact Nat.lt_succ_of_le hj

end New.Data

end
