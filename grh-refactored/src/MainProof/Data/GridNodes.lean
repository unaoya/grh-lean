module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import MainProof.Data.RowIndices
public import Representations.DiscreteSeries.YoungDiagram.General.GridMatching
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.YoungDiagram.Grids.GridNodes
public import MainProof.Data.Sizes.Ranks

/-!
# Index sets, signs and parameters of the two grids

At a node `(i, j)`, `GridIndex` has a base block of `r` or `r + 1` indices and
two families of added blocks. The flag `z` chooses `Y` or `Ỹ`, and the offset
`o` shifts the second family. `gridBlockEquivAt` numbers the base and tracks the
positions in both families. For `Ỹ`, `gridParam` gives the negatives of the
doubled parameters. At the diagonal nodes, `gridDiagEquiv` matches the signs
with one extra point.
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

/-- The doubled parameter at the node `(i, j)` with offset `o` and the infinite place `τ`: an
integer vector on the index set (`HCParam`). For `o = 0` it is twice the
parameter of `Y^i_j` if `z = false`, and minus twice the parameter of `Ỹ^j_i` if `z = true`; see
`gridParameterOnBlocks_false` and `gridParameterOnBlocks_true`. A block of length `s` centred at `c` has the doubled
entries `2c + s - 1, 2c + s - 3, …, 2c - s + 1`. -/
def gridParam (j : ℕ) (τ : D.Φ) : HCParam (D.gridSigns z o i j) :=
  gridParamAt D.basisNumber D.t o z i j (targetParameterAt D.k (D.weight τ) D.halfGap) (fun l ↦ D.liftWeight l τ)

/-- The signs of the space `Y_j` on its index type `D.Y j` (`D.RowIndex` and `j` blocks of length
`t`), which is the node `(0, j)` of grid `Y` with offset `0`. -/
def signsY (j : ℕ) : D.Y j → ℤˣ := D.gridSigns false 0 0 j

/-- Twice the parameter of the space `Y_j` at each infinite place, on the index type `D.Y j`
(`D.RowIndex` and `j` blocks of length `t`): the node `(0, j)` of grid `Y` with offset `0`. -/
def paramY (j : ℕ) : D.Φ → D.Y j → ℤ := fun τ ↦
  gridParamAt D.basisNumber D.t 0 false 0 j
    (targetParameterAt D.k (D.weight τ) D.halfGap) (fun l ↦ D.liftWeight l τ)

variable {z o i}

/-- A step between two nodes inserts the block of a centre `±w_{l+1}`, and each of the two nodes has
a weight: if its index type `n` has cardinality `N`, the weight at `τ` is `⌊N/2⌋ - w_{l+1}(τ)` for
`c = true` and `⌈N/2⌉ - w_{l+1}(τ)` for `c = false`. The ceiling is written `(N + 1) / 2`. -/
def gridWeight (c : Bool) (l : ℕ) (n : Type) [Fintype n] (τ : D.Φ) : ℤ :=
  gridWeightAt c (Fintype.card n) (D.liftWeight (l + 1) τ)

/-- The product over the infinite places of the field `D.E` of the chosen joint harmonic
polynomials (`ThetaLift.jointHarmonic`) for the nodes `(a, b)` and `(i, j)` of grid `z` with offset `o`.
The weights are `D.gridWeight c l`, where `l` gives the centre `±w_{l+1}` of the step and `c` the
rounding. The parameters are negated (`negIf`) if `d` is true, as for the step from `(i, j)` to
`(i + 1, j)`. -/
def gridHarmonic (o : ℕ) (d c : Bool) (l : ℕ) (z : Bool) (a b i j : ℕ) :
    MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z i j × D.GridIndex z a b) ℂ :=
  jointHarmonic (D.gridWeight c l (D.GridIndex z a b)) (D.gridWeight c l (D.GridIndex z i j))
    (negIf d (D.gridParam z o a b)) (negIf d (D.gridParam z o i j)) (D.gridSigns z o a b)
    (D.gridSigns z o i j)

/-! ### Ranks and numbers of negative signs -/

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

/-- With offset `0`, the signs of grid `Ỹ` at the node `(0, 0)` are those of `D.Y 0` (`D.signsY 0`),
with the sign `+1` at the extra point. -/
lemma gridSigns_true_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1 := by
  have h_rank : D.r + 1 - D.k = D.m := by
    have h_size := D.r_add_one
    omega
  exact gridSignsAt_true_zero D.basisNumber (h_rank.symm ▸ D.m_even)

/-- A bijection from the index set of `Y` at `(j, j)` plus one point to that of `Ỹ`. It is the
identity for `j = 0`. For `j > 0` it matches each sign fiber in increasing order. -/
def gridDiagEquiv : ∀ j : ℕ, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j :=
  gridDiagonalEquivAt D.t (orderedGridDiagonalMatching D.basisNumber D.r_add_one D.m_even D.t_odd.pos)

/-- For `j ≤ m` and offset `0`, the signs of `Ỹ` at `(j, j)` are, through `D.gridDiagEquiv j`,
those of `Y` together with the sign `(-1)^j` at the extra point. -/
lemma sumElim_gridSigns_comp_gridDiagEquiv_symm (hj : j ≤ D.m) :
    Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
      D.gridSigns true 0 j j :=
  sumElim_gridSignsAt_comp_gridDiagonalEquivAt_symm D.basisNumber D.r_add_one D.m_even D.t_odd.pos hj

end Nodes

end AdmissibleData

end
