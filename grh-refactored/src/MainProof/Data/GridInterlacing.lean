module

public import MainProof.Data.Sizes.Weights
public import MainProof.Data.GridNodes
public import Representations.DiscreteSeries.YoungDiagram.General.Arithmetic
public import Representations.DiscreteSeries.YoungDiagram.Grids.GridInterlacing
public import MainProof.Data.Defs
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.Ranks

/-!
# Interlacing at the diagonal grid nodes

`gridParamAt_diagonal_interlace` compares the doubled parameters of `Y` and `Ỹ` at
`(m, m)`. The comparison counts the base entries and the
added blocks above a given bound. The cardinality estimate for any node with
`i, j ≤ m` also follows from the lengths of those blocks.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : AdmissibleData P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### Gaps, interlacing and sizes of the parameters -/

/-- For `m ≤ j` and offset `0`, all signs at the node `(i, j)` are `+1`. -/
lemma gridSigns_eq_one (hj : D.m ≤ j) : D.gridSigns z 0 i j = 1 := by
  have h_rank : D.r + z.toNat ≤ D.k + j := by grind [D.r_add_one, Bool]
  exact gridSignsAt_eq_one D.basisNumber z h_rank

/-- For `i, j ≤ m` and offset `0`, all entries of the doubled parameter at the node `(i, j)` have
absolute value at most `⌈20 b⌉`, where `b = D.b = exp D.logB`. -/
lemma abs_gridParam_le (hi : i ≤ D.m) (hj : j ≤ D.m) (x : D.GridIndex z i j) :
    |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  have h_top : 10 * D.liftWeight (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by
    rify
    linarith [D.liftWeight_le_two_mul_b (le_refl (2 * D.m)) τ, Nat.le_ceil (20 * D.b)]
  have hm : 0 < D.m := (by decide : 0 < 10000).trans_le D.ten_thousand_le_m
  have h := abs_gridParamAt_le_ten_mul_liftWeightAt D.basisNumber z D.r_add_one
    D.k_pos hm (D.weight τ) D.halfGap D.k_add_t_add_one_le_halfGap hi hj x
  exact h.trans (by exact_mod_cast h_top)

/-- For `i, j ≤ m`, the node `(i, j)` of either grid has rank at most `2 * D.n m`, where
`D.n m = k + m (t + 1)`. -/
lemma card_gridIndex_le (hi : i ≤ D.m) (hj : j ≤ D.m) :
    Fintype.card (D.GridIndex z i j) ≤ 2 * D.n D.m :=
  calc
    _ = card (GridNodeIndex D.RowIndex D.t z i j) :=
      Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j))
    _ ≤ 2 * D.n D.m :=
      card_gridNodeIndex_le_two_mul_columnStageRank z
        (by simpa only [D.card_rowIndex] using D.r_add_one) hi hj

instance : Nonempty (D.GridIndex z i j) :=
  Nonempty.map (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j)).symm
    (nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty D.RowIndex) D.t z i j)

end Nodes

end AdmissibleData

end
