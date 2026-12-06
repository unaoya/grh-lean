module

public import AutomorphicTheory.Weil.DualPair.FiniteAction

/-!
# Local components of central scalars

At a finite place `w`, the global scalar `scalarFin n ν` is the diagonal matrix with entry `ν.1 w`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Matrix Gf

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- The component at a finite place `w` of the scalar element `ν` is the scalar matrix `ν w`. -/
@[simp] lemma scalarFin_atPlace (ν : unitary (𝔸f E)) (w : FinPlace E) :
    ((scalarFin n ν).atPlace w).1 = diagonal fun _ : n ↦ ν.1 w :=
  diagonal_map rfl

end AutomorphicForm

end
