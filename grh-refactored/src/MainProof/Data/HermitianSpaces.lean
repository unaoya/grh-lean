module

public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import MainProof.Data.Defs
public import Representations.SchurModule.YoungDiagram.Indices.TargetParameter
public import MainProof.Data.Sizes.Ranks
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters
public import MainProof.Data.Sizes.LogBound
public import Representations.DiscreteSeries.YoungDiagram.Indices.IndexCounts
public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import AutomorphicTheory.AutomorphicForm.Spaces.Forms
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import Representations.DiscreteSeries.YoungDiagram.General.GridMatching
public import Representations.DiscreteSeries.YoungDiagram.Grids.GridNodes
public import Representations.DiscreteSeries.YoungDiagram.General.Arithmetic
public import Representations.DiscreteSeries.YoungDiagram.Grids.GridInterlacing
public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic
public import Representations.SchurModule.YoungDiagram.General.Blocks
public import Representations.SchurModule.YoungDiagram.Weights.WeightParameters
public import AutomorphicTheory.Weil.YoungDiagram.Grids.TargetParameter
public import AutomorphicTheory.Weil.YoungDiagram.Parameters.CentreSystem
public import Representations.DiscreteSeries.YoungDiagram.Parameters.GridBlocks
public import AutomorphicTheory.Weil.YoungDiagram.Parameters.GridCentres
public import AutomorphicTheory.Weil.YoungDiagram.Grids.GridCentres
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Idele
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedSpaces
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.AutomorphicForm.Spaces.StandardLines
public import AutomorphicTheory.AutomorphicForm.Spaces.LiftTowerGrading

/-! # HermitianSpaces -/

/-! ## 添字の集合 -/

section LiftIndices

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

open Set in
/-- The natural numbers j with 1 ≤ j ≤ m, for the number m of the data; they index the lifts. -/
abbrev LiftIndex : Set ℕ := Icc 1 D.m

variable (j : ℕ)

/-- The basis indices of X_j other than the last: a set with n_j − 1 elements. -/
abbrev InitIndex : Type := Fin (D.n j - 1)

/-- The basis index set of X_j: n_j − 1 indices together with one extra point for the last basis
vector. -/
abbrev X : Type := DiscreteSeries.ColumnBasisIndex (D.n j)

end AdmissibleData
end

end LiftIndices

section RowIndices

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section IndexTypes

open Fintype

section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

/-- The shape of Y₀: ϱ = `AdmissibleData.ϱ` hyperbolic planes, the basis indices of X₀, and the last
of them as distinguished index. -/
abbrev shape : Shape := rowBasisShape (D.n 0) D.m

/-- The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, the middle vector z, and e*₁, …,
e*_ϱ. -/
abbrev RowIndex : Type := RowBasisIndex (D.n 0) D.m

/-- The basis index set of Y_j: `AdmissibleData.RowIndex` followed by j blocks of t indices each. -/
abbrev Y : Type := RowStageIndex (D.n 0) D.t D.m j

/-- The index set `AdmissibleData.RowIndex` of the basis of the hermitian space Y₀ over E has `r = D.r`
elements. For the admissible data `D`, Y₀ is the first space of the chain of `m = D.m` theta lifts
from U(Y₀) to U(Y_m). -/
lemma card_rowIndex : card D.RowIndex = D.r := by
  have hk : 0 < D.n 0 := by simpa only [D.n_apply_zero] using D.k_pos
  calc
    card D.RowIndex = D.n 0 + D.m - 1 := card_rowBasisIndex hk D.two_le_m D.m_even
    _ = D.r := by
      have hr := D.r_add_one
      rw [D.n_apply_zero]
      omega

/-- A logarithmic bound on the rank `r` (`AdmissibleData.HasLogBound`: `r ≤ exp l` if `u` is `true`,
`exp l ≤ r` if `u` is `false`) also holds for the number of basis indices of Y₀, which is `r`. -/
instance {u : Bool} {l : ℝ} [D.HasLogBound u D.r l] : D.HasLogBound u (card D.RowIndex) l := by
  rwa [D.card_rowIndex]

/-- Number the basis indices of Y₀ from 0 to r − 1. -/
def basisNumber : D.RowIndex ≃ Fin D.r :=
  (rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)

/-- Twice the entry numbered `D.basisNumber i` of the target parameter `SchurModule.targetParameterAt` at
the place τ: the doubled parameter on W_j and on Y₀. The entries of the target parameter at τ are
k/2 − 1, k/2 − 2, … (k − 1 of them), then h₂ − w₁(τ), …, h₂ − w_m(τ), with
w_a = `AdmissibleData.WeightScales.liftWeight` a the weights of the lifts and h₂ = `D.halfGap` half the gap between
consecutive weights. -/
def paramW (i : D.RowIndex) : ℤ := paramWAt D.basisNumber (targetParameterAt D.k (D.weight τ) D.halfGap) i

/-- The signs ±1 of W_j on the indices i in `AdmissibleData.RowIndex`: −1 when the number
`D.basisNumber i` in {0, …, r − 1} is at least `D.posRank j` = k + j − 1, and +1 otherwise. -/
def signsW (i : D.RowIndex) : ℤˣ := signsWAt D.basisNumber D.k j i

end AdmissibleData

end

end IndexTypes

end
end

end RowIndices

section LiftRanks

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) {w : FinPlace D.E}

lemma card_X : card (D.X j) = D.n j :=
  card_columnBasisIndex (by grind [AdmissibleData.TowerRanks.n_apply])

end AdmissibleData

end ColumnDefs

end
end

end LiftRanks

section IndexCounts

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

open Rows

namespace AdmissibleData

open Finset Nat Fintype

variable {P : Parameters} (D : AdmissibleData P)

/-- The row index with `D.t` extra positions has `D.r + D.t` elements. -/
lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by
  rw [Fintype.card_sum, card_rowIndex, Fintype.card_fin]

end AdmissibleData
end

end IndexCounts

section Forms

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Exchange Finset Fintype Nat

variable {P : Parameters} (D : AdmissibleData P)

variable {D}

instance (j : ℕ) : Nonempty (D.Y j) := .map (BlockIndex.firstBlock j) inferInstance

end AdmissibleData

end
end

end Forms

/-! ## 節点の添字・符号・助変数 -/

section GridNodes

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

/-- The index set of the node `(i, j)`. For `z = false` (grid `Y`) it is `D.RowIndex` with `i`
and then `j` blocks of length `t`. For `z = true` (grid `Ỹ`) it is `D.RowIndex ⊕ Unit` with `i`
blocks of length `t + 1` and `j` blocks of length `t - 1`. -/
protected def GridIndex (j : ℕ) : Type := GridNodeIndex D.RowIndex D.t z i j
  deriving Fintype, DecidableEq

/-- The standard node has base `D.RowIndex` and block length `D.t`. -/
lemma gridIndex_eq_gridNodeIndex (j : ℕ) :
    D.GridIndex z i j = GridNodeIndex D.RowIndex D.t z i j :=
  rfl

/-- The signs at the node `(i, j)` with offset `o`; the grids are the case `o = 0`, the triangles
the case `i = 0`. The base index with number `n` has the sign `entrySign o j (n + 1 - k)`, and the
added blocks have the sign `+1`. -/
def gridSigns (j : ℕ) (x : D.GridIndex z i j) : ℤˣ :=
  gridSignsAt D.basisNumber D.k D.t o z i j x

/-- The signs of the space `Y_j` on its index type `D.Y j` (`D.RowIndex` and `j` blocks of length
`t`), which is the node `(0, j)` of grid `Y` with offset `0`. -/
def signsY (j : ℕ) : D.Y j → ℤˣ := D.gridSigns false 0 0 j

/-- Twice the parameter of the space `Y_j` at each infinite place, on the index type `D.Y j`
(`D.RowIndex` and `j` blocks of length `t`): the node `(0, j)` of grid `Y` with offset `0`. -/
def paramY (j : ℕ) : D.Φ → D.Y j → ℤ := fun τ ↦
  gridParamAt D.basisNumber D.t 0 false 0 j
    (targetParameterAt D.k (D.weight τ) D.halfGap) (fun l ↦ D.liftWeight l τ)

variable {z o i}

/-- The node `(i, j)` has rank `r + i t + j t` in grid `Y`, and `r + 1 + i (t + 1) + j (t - 1)` in
grid `Ỹ`, where it is the space `Ỹ^j_i`. -/
lemma card_gridIndex : Fintype.card (D.GridIndex z i j) =
    D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := by
  calc
    Fintype.card (D.GridIndex z i j) = Fintype.card (GridNodeIndex D.RowIndex D.t z i j) :=
      Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j))
    _ = _ := by rw [card_gridNodeIndex, D.card_rowIndex]

/-- With offset `0`, the node `(i, j)` has `⌊(m - j)/2⌋` negative signs in grid `Y` and
`⌊(m - j + 1)/2⌋` in grid `Ỹ` (the space `Ỹ^j_i`), where `m - j` is truncated at `0`. -/
lemma negCount_gridSigns (z : Bool) (i j : ℕ) :
    negCount (D.gridSigns z 0 i j) = (D.m - j + z.toNat) / 2 :=
  negCount_gridSignsAt D.basisNumber D.k D.t D.m D.r_add_one z i j

end Nodes

end AdmissibleData

end
end

end GridNodes

section GridInterlacing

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

/-- For `m ≤ j` and offset `0`, all signs at the node `(i, j)` are `+1`. -/
lemma gridSigns_eq_one (hj : D.m ≤ j) : D.gridSigns z 0 i j = 1 := by
  have h_rank : D.r + z.toNat ≤ D.k + j := by grind [D.r_add_one, Bool]
  exact gridSignsAt_eq_one D.basisNumber z h_rank

end Nodes

end AdmissibleData

end
end

end GridInterlacing

section Parameters

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Rows

open Exchange

noncomputable section

namespace AdmissibleData

open Fintype Function Finset BlockIndex Exchange

section Steps

variable {j : ℕ} {P : Parameters} (D : AdmissibleData P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- The separation `D.gap - D.t - 2` of the centres is at least `500 (N + N') ^ 3` for the ranks
`N`, `N'` of two nodes `(i, j)`, `(i', j')` of a grid with `i, j, i', j' ≤ m`. -/
lemma mul_card_gridIndex_add_pow_three_le {i' j' : ℕ} (hi : i ≤ D.m) (hj : j ≤ D.m) (hi' : i' ≤ D.m)
    (hj' : j' ≤ D.m) :
    500 * (card (D.GridIndex z i j) + card (D.GridIndex z i' j')) ^ 3 ≤ D.gap - D.t - 2 := by
  rw [Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j)),
    Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i' j'))]
  exact DiscreteSeries.mul_card_gridNodeIndex_add_pow_three_le
    (by simpa only [D.card_rowIndex] using D.r_add_one) hi hj hi' hj'
    (D.nat_le_of_hasLogBound :
      500 * (2 * D.n D.m + 2 * D.n D.m) ^ 3 + D.t + 2 ≤ D.gap)

end Steps

end AdmissibleData

end
end

end Parameters

/-! ## 重み -/

section TargetWeylDimension

open CyclotomicTower SchurModule

@[expose] public section

namespace AdmissibleData

/-- The cardinality of the Weyl index for the branching columns of the terminal row. -/
noncomputable abbrev targetWeylDimension {P : Parameters} (D : AdmissibleData P) : ℕ :=
  Fintype.card (WeylIndex (D.Y D.m)
    (branchingColumnCountsAt
      (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (keptColumnsAt D.k D.t D.halfGap)))

end AdmissibleData
end

end TargetWeylDimension

section WeightParameters

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section Diagrams

open Finset

section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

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
lemma keptColumns_le_columnCount (τ : D.Φ) (u : ℕ) :
    (keptColumnsAt D.k D.t D.halfGap) u ≤ D.liftColumnCounts τ u := by
  exact keptColumnsAt_le_columnCountAt
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
    D.k_add_t_add_one_le_halfGap (firstWeight := D.liftWeight 1 τ)
    (by rw [D.liftWeight_succ 0 τ, AdmissibleData.TowerRanks.gap]; omega) (firstRowExcessAt D.aPlaces D.a τ) u

/-- The weight `μ(Y_m)` at `τ` has at most `Δ = D.gap` columns of each height `u ≥ k`. -/
lemma columnsY_le (τ : D.Φ) {u : ℕ} (hu : D.k ≤ u) :
    branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap) τ u ≤ D.gap := by
  exact branchingColumnsAt_columnCountAt_le_two_mul_halfGap
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k) hu
    D.t D.halfGap (D.liftWeight 1 τ) (firstRowExcessAt D.aPlaces D.a τ)

end AdmissibleData

end

end Diagrams

end
end

end WeightParameters

/-! ## 符号と倍の助変数 -/

section TargetParameter

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Ideal

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The number ϱ lies between m/4 and m, so that `exp (logX / 2 - 4) ≤ ϱ ≤ exp (logX / 2 + 2)`;
`u` chooses between the upper and the lower bound. -/
instance {u : Bool} : D.HasLogBound u D.ϱ (D.logX / 2 + (if u then 2 else -4)) := by
  exact .of_mem_Icc (D.m / 4) D.m
    (rowHyperbolicRank_mem_Icc ((by decide : 6 ≤ 10000).trans D.ten_thousand_le_m))
    (by cases u <;> grind [D.scale_inequalities])

end AdmissibleData

namespace AdmissibleData

section RowKernel

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) (v : D.Φ)

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`AdmissibleData.signsY` of Y₀. -/
instance hasGap_signsY_paramW :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW v)).HasGap D.gap :=
  hasGap_gridParamAt (z := false) (o := 0) (i := 0) (j := 0)
    D.basisNumber D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v)

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`AdmissibleData.signsW` of W_j. -/
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap :=
  hasGap_paramWAt (t := D.t) (weight := D.weight v) D.basisNumber D.k_pos
    D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v) j
    (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight j v)

end RowKernel

end AdmissibleData

end
end

end TargetParameter

section Forms

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Exchange Finset Fintype Nat

variable {P : Parameters} (D : AdmissibleData P)

variable {D}

variable (D)

/-- The doubled parameter `D.paramY D.m` of `Y_m` lists, in some order, the entries of twice the
Harish-Chandra parameter λ + ρ of the weight λ with column numbers `(branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap))` and determinant
exponent `D.lastEntry D.m`. -/
lemma isHCParam_paramY : IsHCParam (branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) (D.paramY D.m) := by
  exact DiscreteSeries.isHCParam_gridParamAt_lastRowStage D.basisNumber D.r_add_one
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
    (Nat.lt_of_lt_of_le (by decide : 0 < 10000) D.ten_thousand_le_m)
    D.m_even D.k_even D.r_odd D.t_odd D.k_add_t_add_one_le_halfGap
    D.weight (firstRowExcessAt D.aPlaces D.a)
    (fun τ ↦ (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 τ))

end AdmissibleData

end
end

end Forms

/-! ## 目標の助変数と中心 -/

section GridCentres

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

grind_pattern targetParameter_add_liftWeight_gap => targetParameterAt D.k (D.weight τ) D.halfGap p, D.liftWeight j τ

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
end

end GridCentres

/-! ## エルミート空間 -/

section GradedLiftSpaces

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Ideal Seesaw

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- For index j, the finite idele (a/ā) raised to ⌈(m−j)/2⌉, exponent zero for j ≥ m, where a is
the idele `NumberFields.divideByStarGeneratorIdele`. -/
def latticeScale : unitary (𝔸f D.E) := divStar (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) ^ ((D.m - j + 1) / 2)

/-- For j < m, a bijection from the indices of X_j plus 2ϱ + 1 − j string indices to those of Y_j:
`MatrixAlgebra.Shape.besselIndexEquiv` for j = 0, an arbitrary one (the two sides have the same number of
elements) otherwise. -/
abbrev indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j :=
  stageIndexEquiv D.shape.besselIndexEquiv (fun j hj ↦ by
    simp
    grind [AdmissibleData.TowerRanks.n_apply])

/-- The hermitian space `Y_j` is standard at and above `D.m`. Below `D.m` it has the
prescribed graded Gram matrix and a lattice basis adapted to the chosen places. -/
abbrev spaceY : Space D.E (D.Y j) (D.signsY j) :=
  spaceAtGradingCutoff (D.indexEquivY j) (finCongr (Fintype.card_fin (D.n j - 1)).symm)
    D.N_prime.pos (by intro hj; exact D.gridSigns_eq_one hj)
    (by
      intro hj
      exact (D.negCount_gridSigns false 0 j).trans (by grind))
    (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero
      (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α)
    (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq
      D.N_modEq_one_conductor
      D.piN_mul_star).algebraMap_eq_mul_star
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)

/-- For `D.m ≤ j` the space `Y_j` is standard: all its signs are `1` and its point is `1`. -/
private lemma isStd_spaceY_of_le (hj : D.m ≤ j) : (D.spaceY j).IsStd := by
  simp only [spaceY, spaceAtGradingCutoff, ite_eq_left hj]
  exact isStd_signedSpace (D.gridSigns_eq_one hj)

/-- For `j < D.m` the Gram matrix of `Y_j` is `gradedGram`: the identity on `X_j` and antidiagonal
on a string of `2 ϱ + 1 - j` further vectors, with entries `1` except for `-N` at the middle vector
if there is one. -/
lemma spaceY_gram_eq (hj : j < D.m) :
    (D.spaceY j).J = gradedGram (D.indexEquivY j hj) (D.N : D.E) := by
  exact (spaceAtGradingCutoff_gram_and_lattice_basis (D.indexEquivY j) (finCongr (Fintype.card_fin (D.n j - 1)).symm)
    D.N_prime.pos (by intro hj; exact D.gridSigns_eq_one hj)
    (by
      intro hj
      exact (D.negCount_gridSigns false 0 j).trans (by grind))
    (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero
      (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α)
    (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq
      D.N_modEq_one_conductor
      D.piN_mul_star).algebraMap_eq_mul_star
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) hj).1

/-- The last space Y_m is standard: all its signs are +1 and its point is 1. -/
instance isStd_spaceY_last : (D.spaceY D.m).IsStd := by
  exact isStd_spaceY_of_le D D.m le_rfl

/-- For index j, the diagonal hermitian space W_j of rank r over E whose diagonal entries are the
signs `D.signsW j`. -/
abbrev spaceW : Space D.E D.RowIndex (D.signsW j) := signedSpace D.E (D.signsW j)

end AdmissibleData

end
end

end GradedLiftSpaces

section LiftSpaces

open AutomorphicForm CyclotomicTower DiscreteSeries UnitaryGroups

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

instance instIsStdERowIndexSpaceWM : (D.spaceW D.m).IsStd :=
  -- `D.posRank D.m = D.r`, so that every index has the sign `+1`
  isStd_signedSpace (funext fun i ↦ by simp [signsW, signsWAt, positiveRankAt, ← r_add_one])

end AdmissibleData

end

end LiftSpaces

section LiftTowerGrading

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open WeilData NeZero
variable {P : Parameters} {D : AdmissibleData P}

/-- The grading of `Y_k` as `X_k` plus a string of length `2 ϱ + 1 - k`, indexed by
`D.indexEquivY k`. As `D.m = 2 ϱ + 2`, the hypothesis says `k < D.m` and the length is
`D.m - 1 - k`. The constant of the generic character, `-(j * (D.M * P.deltaE D.towerExp))⁻¹` with
`j` the purely imaginary element of `Weil.WeilData`, does not depend on `k`. -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) :
    Grading (D.spaceY k) D.N (D.X k) (2 * D.ϱ + 1 - k) :=
  Grading.mk (D.indexEquivY k (by grind)) (D.spaceY_gram_eq k (by grind)) (by simp [ne])
    ⟨-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹, by
      simp [ne, ne_zero_of_differentIdeal_eq_span P.differentIdeal_eq_span_deltaE,
        ← coe_star_ringOfIntegers, P.star_deltaE, j_ne_zero]⟩

end AdmissibleData

@[expose] public section

noncomputable section

namespace AdmissibleData

open Seesaw WeilData NeZero

variable {P : Parameters} {D : AdmissibleData P}

open Fintype

variable (D) in
/-- The numbering of the final basis. List the initial block in the order `D.basisNumber`,
followed by the `D.m` blocks of size `D.t`, each in its `Fin D.t` order. -/
abbrev lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m :=
  (BlockIndex.equivFin (t := D.t) D.basisNumber D.m).trans (finCongr (by
    have h_card : card (D.Y D.m) = card (D.InitIndex D.m) := by
      simp only [BlockIndex.card, card_sum, Fintype.card_fin, card_unique]
      grind [DiscreteSeries.rowHyperbolicRank, AdmissibleData.TowerRanks.n_apply]
    simpa only [BlockIndex.card, D.card_rowIndex, Fintype.card_fin] using h_card))

variable (D) in
/-- The basis of the final space `D.spaceY D.m` has `D.n D.m - 1` elements. -/
lemma card_Y_m : card (D.Y D.m) = D.n D.m - 1 :=
  (card_congr D.lastIndexEquiv).trans (Fintype.card_fin _)

end AdmissibleData

end
end
end
end

end LiftTowerGrading
