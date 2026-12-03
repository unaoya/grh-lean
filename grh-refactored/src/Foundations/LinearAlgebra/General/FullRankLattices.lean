module

public import Foundations.LinearAlgebra.General.Topology
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Full-rank lattices in complex vector spaces

`MatrixAlgebra.IsFullRankLattice` packages discreteness and the real spanning condition for an
integer submodule of a finite-dimensional complex vector space.
-/

open MatrixAlgebra

@[expose] public section

namespace MatrixAlgebra

/-- The subgroup `L` of `V` is a lattice of full rank: it is discrete and spans `V` over the
reals. -/
class abbrev IsFullRankLattice {V : Type*} [FinComplexSpace V] (L : Submodule ℤ V) :=
  DiscreteTopology L, IsZLattice ℝ L

end MatrixAlgebra
