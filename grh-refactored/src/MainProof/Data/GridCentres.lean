module

public import MainProof.Data.GridInterlacing
public import AutomorphicTheory.Weil.YoungDiagram.Parameters.CentreSystem
public import Representations.DiscreteSeries.YoungDiagram.Parameters.GridBlocks
public import AutomorphicTheory.Weil.YoungDiagram.Parameters.GridCentres
public import AutomorphicTheory.Weil.YoungDiagram.Grids.GridCentres
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# Centres and parameter correspondence along grid steps

The parameter of a grid node consists of a stem and blocks centred at signed
lift weights. `gridCentres` specifies their lengths and signs, and
`isSeparated_gridCentres` proves the parity and separation conditions.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : AdmissibleData P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The entries of the target parameter at `τ` are strictly decreasing. -/
lemma targetParameter_strictAnti : StrictAnti (targetParameterAt D.k (D.weight τ) D.halfGap) :=
  strictAnti_targetParameterAt D.k (D.weight τ) D.halfGap (by
    have h_size := D.k_add_t_add_one_le_halfGap
    omega)

/-- The centre `-D.liftWeight j τ` is at distance at least `D.halfGap` from the entries of
`targetParameterAt D.k (D.weight τ) D.halfGap`. The entry `p` lies above it if `p < D.posRank j = k + j - 1`, and below it
otherwise. -/
lemma targetParameter_add_liftWeight_gap (j : ℕ) (τ : D.Φ) (p : ℕ) :
    if p < D.posRank j then D.halfGap ≤ targetParameterAt D.k (D.weight τ) D.halfGap p + D.liftWeight j τ
    else targetParameterAt D.k (D.weight τ) D.halfGap p + D.liftWeight j τ ≤ -D.halfGap := by
  exact targetParameterAt_add_liftWeightAt_gap (weight := D.weight τ) (j := j)
    D.k_pos (by have h_size := D.k_add_t_add_one_le_halfGap; omega)
    (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight j τ) p

/-- The centres of the grid `z` at `τ`: for `l < m` an up centre `w_(l+1)`, named `inl l`, and a
down centre `-w_(l+1)`, named `inr l`. The lengths are `t` in grid `Y`, and `t + 1` and `t - 1` in
grid `Ỹ`. The stem is the parameter on the base. In grid `Ỹ` this is the negative of the system of
the spaces `Ỹ^i_j`, whose up and down centres are exchanged. -/
def gridCentres (z : Bool) : CentreSystem (ℕ ⊕ ℕ) :=
  gridCentresAt D.r D.t D.m z (targetParameterAt D.k (D.weight τ) D.halfGap)
    (fun j ↦ D.liftWeight j τ)

end Nodes

/-- At an infinite place `τ` of the field `D.E`, the centres `±w_(l+1)(τ)`, `l < m`, of the grid `z`
are separated by `Δ - t - 2`. The block lengths have the parity of the size of the stem, the
parameter on the base. For each centre `c`, the doubled entries of the stem and of the blocks of the
other centres are at distance at least `Δ - t - 2` plus the block length of `c` from `2c`. -/
lemma isSeparated_gridCentres {P : Parameters} (D : AdmissibleData P) (τ : D.Φ) (z : Bool) :
    (D.gridCentres τ z).IsSeparated (D.gap - D.t - 2) :=
  isSeparated_gridCentresAt z D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd

end AdmissibleData

end
