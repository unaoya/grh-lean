module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import MainProof.Data.HermitianSpaces
public import Representations.DiscreteSeries.YoungDiagram.General.GridMatching
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.YoungDiagram.Grids.GridNodes
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Defs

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




/-- The doubled parameter at the node `(i, j)` with offset `o` and the infinite place `τ`: an
integer vector on the index set (`HCParam`). For `o = 0` it is twice the
parameter of `Y^i_j` if `z = false`, and minus twice the parameter of `Ỹ^j_i` if `z = true`; see
`gridParameterOnBlocks_false` and `gridParameterOnBlocks_true`. A block of length `s` centred at `c` has the doubled
entries `2c + s - 1, 2c + s - 3, …, 2c - s + 1`. -/
def gridParam (j : ℕ) (τ : D.Φ) : HCParam (D.gridSigns z o i j) :=
  gridParamAt D.basisNumber D.t o z i j (targetParameterAt D.k (D.weight τ) D.halfGap) (fun l ↦ D.liftWeight l τ)



variable {z o i}

/-- A step between two nodes inserts the block of a centre `±w_{l+1}`, and each of the two nodes has
a weight: if its index type `n` has cardinality `N`, the weight at `τ` is `⌊N/2⌋ - w_{l+1}(τ)` for
`c = true` and `⌈N/2⌉ - w_{l+1}(τ)` for `c = false`. The ceiling is written `(N + 1) / 2`. -/
def gridWeight (c : Bool) (l : ℕ) (n : Type) [Fintype n] (τ : D.Φ) : ℤ :=
  gridWeightAt c (Fintype.card n) (D.liftWeight (l + 1) τ)


/-! ### Ranks and numbers of negative signs -/



/-- With offset `0`, the signs of grid `Ỹ` at the node `(0, 0)` are those of `D.Y 0` (`D.signsY 0`),
with the sign `+1` at the extra point. -/
lemma gridSigns_true_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1 := by
  have h_rank : D.r + 1 - D.k = D.m := by
    have h_size := D.r_add_one
    omega
  exact gridSignsAt_true_zero D.basisNumber (h_rank.symm ▸ D.m_even)



end Nodes

end AdmissibleData

end
