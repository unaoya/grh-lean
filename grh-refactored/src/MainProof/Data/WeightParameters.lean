module

public import MainProof.Data.Sizes.Weights
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.SchurModule.YoungDiagram.Indices.TargetParameter
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import Representations.SchurModule.YoungDiagram.General.Blocks
public import Representations.SchurModule.YoungDiagram.Weights.WeightParameters

/-!
# Harish-Chandra parameters, weights and lift diagrams of the definite spaces

A weight is given by its last entry and by the number of columns of each height of its Young diagram
at each infinite place of `E`. This file fixes the weights on the spaces `X_j` and `Y_m`. It defines
the Harish-Chandra parameters of the `X_j` and of `Y_m` in decreasing order, the highest weights
`μ(X_j)` and `μ(Y_m)`, and the diagrams of the lifts between the `X_j`. It computes the columns and
bounds the rows of these diagrams, and it shows that `μ(X_m)` and `μ(Y_m)` interlace.

## Main definitions and results

* `SchurModule.columnCountsAt`, `AdmissibleData.lastEntry`: the columns and the last entry of the weight on
  `X_j`.
* `SchurModule.keptColumnsAt`, `SchurModule.branchingColumnCountsAt`: the columns of the weight on `Y_m`, obtained by
  branching.
* `SchurModule.doubledColumnParameterAt`, `AdmissibleData.weightX`, `SchurModule.liftDiagramAt`: the doubled parameters and the
  weights of the `X_j`, and the diagrams of the lifts.
* `SchurModule.highestWeightEntry_eq_lastWeightEntryAt_add_sum_columnCountAt` and
  `SchurModule.highestWeightEntry_doubledRowParameterAt_eq_lastWeightEntryAt_add_sum`:
  the weights in terms of their columns.

Notions from other files:
* `AdmissibleData`: data `D` for parameters `P : CyclotomicTower.Parameters`. They give a CM field `E`, the number
  `m = D.m` of lifts and a rank `r = D.r`. From these come `k = D.k = r + 1 - m`, `t = D.t = 5 r`,
  the ranks `n_j = D.n j = k + j (t + 1)` and the gap `Δ = D.gap = 2 * D.halfGap = 2 r ^ 8`.
* `X_j`, `Y_m`: the standard definite hermitian spaces over `E` of ranks `n_j` and `n_m - 1`. Lift
  `j + 1` is the theta lift from forms on `U(X_j)` to forms on `U(X_{j+1})`. Branching is the
  restriction of representations from `U(X_m)` to `U(Y_m)`. This file has only their weights.
* `AdmissibleData.Φ`: the set of infinite places of `E`.
* `AdmissibleData.a`, `AdmissibleData.aPlaces`: the integer `a = x b`, for the scales `x` and `b` of the data,
  and the set of `a`-places, the places `≡ 1` modulo `P.q₀`.
* `AdmissibleData.liftWeight`: the weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at `σ`, with `κ = D.weight`. It is
  not to be confused with the column count `SchurModule.columnCountsAt`.
* `SchurModule.targetParameterAt`: the sequence `λ^Y = (k/2 - 1, …, 1 - k/2; -κ_{1/2}, -κ_{3/2}, …)` at a
  place, where `κ_{i - 1/2} = κ_i - Δ / 2`.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-!
## Parameters, weights and lift diagrams of the definite spaces

Parameters are doubled, so that they are integers; weights are not doubled. Entries and rows are
numbered from `0`.
-/

section Diagrams

open Finset

/-! ## Standard data -/

section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-! ### The parameters and weights of the spaces `X_j` -/

/-- The last entry of the weight on `X_j` at the place `τ`: it is `0` for
`j = 0`, else `⌊n_{j−1} / 2⌋ − κ_j(τ)`, with `n_j = D.n j` the rank `k + j (t + 1)` and
`κ_j(τ) = D.liftWeight j τ`. -/
def lastEntry (j : ℕ) (τ : D.Φ) : ℤ :=
  lastWeightEntryAt j (D.n (j - 1)) (D.liftWeight j τ)

/-- Entry `p` of the highest weight `μ(X_j)` at the place `τ`: the decreasing parameter less the
block `[n_j]`, where `n_j = D.n j` is the rank of `X_j`. Both `doubledColumnParameterAt` and `twiceBlockEntry` are
doubled, and the division by `2` is exact (`two_mul_highestWeightEntry_doubledColumnParameterAt`). -/
def weightX (j : ℕ) (τ : D.Φ) (p : ℕ) : ℤ :=
  highestWeightEntry (D.n j) p (doubledColumnParameterAt D.k D.t (firstRowExcessAt D.aPlaces D.a τ) (fun l ↦ D.liftWeight l τ) p)

/-! ### The parameter and the weight of `Y_m` -/

/-- Entry `p` of the highest weight `μ(Y_m)` at the place `τ`: the decreasing parameter less the
block `[n] = ((n - 1) / 2, …, (1 - n) / 2)` for the rank `n = n_m - 1` of `Y_m`. Both
the row parameter and `twiceBlockEntry` are doubled, and the division by `2` is exact
(`two_mul_highestWeightEntry_doubledRowParameterAt`). -/
def weightY (τ : D.Φ) (p : ℕ) : ℤ :=
  highestWeightEntry (D.n D.m - 1) p
    (doubledRowParameterAt D.k D.t (targetParameterAt D.k (D.weight τ) D.halfGap)
      (fun j ↦ D.liftWeight j τ) p)

/-- The columns of height `u` that keep their height under branching are at most as many as all
columns of height `u` at `τ`. With `μ = μ(X_m)`, `μ' = μ(Y_m)` and `u = p + 1 < n_m` this is
`μ'_p - μ_{p+1} ≤ μ_p - μ_{p+1}`. Together with `μ_{p+1} ≤ μ'_p` it says
that the weights interlace. -/
lemma keptColumns_le_columnCount (τ : D.Φ) (u : ℕ) : (keptColumnsAt D.k D.t D.halfGap) u ≤ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ u := by
  exact keptColumnsAt_le_columnCountAt
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
    D.k_add_t_add_one_le_halfGap (firstWeight := D.liftWeight 1 τ)
    (by rw [D.liftWeight_succ 0 τ, AdmissibleData.gap]; omega) (firstRowExcessAt D.aPlaces D.a τ) u

/-- The weight `μ(Y_m)` at `τ` has at most `Δ = D.gap` columns of each height `u ≥ k`. -/
lemma columnsY_le (τ : D.Φ) {u : ℕ} (hu : D.k ≤ u) : (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) τ u ≤ D.gap := by
  exact branchingColumnsAt_columnCountAt_le_two_mul_halfGap
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k) hu
    D.t D.halfGap (D.liftWeight 1 τ) (firstRowExcessAt D.aPlaces D.a τ)

end AdmissibleData

end

end Diagrams

end
