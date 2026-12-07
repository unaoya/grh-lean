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
public import MainProof.Data.GridNodes

/-! # GridNodes -/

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

variable {z o i}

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
end

end GridNodes
