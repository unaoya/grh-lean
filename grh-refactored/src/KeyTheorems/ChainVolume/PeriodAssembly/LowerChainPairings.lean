module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.DeltaFormPairing
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.DefiniteDeltaForms
public import AutomorphicTheory.AutomorphicForm.GLn.DualPairingBounds
public import AutomorphicTheory.ThetaLift.PathPeriods.GridPeriodTransfer
public import KeyTheorems.Exchange.Squares.NumberedGridTurnData
public import KeyTheorems.ChainVolume.GridPaths.PathData

/-!
# Pairings and transfer data for the lower chain

A delta form reads the value of a dual-weight form under integration. Numbered
turns carry the first-path datum, and the normalized terminal period determines
the first-path period at the fixed evaluation point.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open Rows

noncomputable section


namespace ThetaLift

open NumberField Space Matrix Fintype

/-- Carry the initial datum through all the turns of a numbered grid. -/
def numberedLastPathDatum {I Θ : Type} [Fintype I] [DecidableEq I]
    {R : Θ → Type} [∀ θ, CommRing (R θ)] [∀ θ, Fintype (R θ)] {r m : ℕ}
    (number : I ≃ Fin r) (t : ℕ)
    (diagonalCorner : ∀ j : ℕ, GridCorner (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2)
      (GridNodeIndex I t false (j + 1) j) Unit)
    (diagonalNumbering : ∀ j, (diagonalCorner j).OppositeVerticesEquiv)
    (χ : ∀ θ, GridNode × GridNode → MulChar (R θ) ℂ) (ψ : ℕ → ∀ θ, AddChar (R θ) ℂ)
    (initial : ∀ θ, GridEdgeTuple (R θ) (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :
    ∀ θ, GridEdgeTuple (R θ) (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ :=
  applyGridPathTurns (numberedGridTurnDatum number t diagonalCorner diagonalNumbering χ ψ)
    (m ^ 2) (.first m) initial


/-- A bound for tuples along the last path, with one vector choice at each turn
and one matrix choice on each edge of the two rows. -/
abbrev lastPathGridTupleCountBound (R : Type*) [Fintype R] (m rank : ℕ) : ℕ :=
  gridPathDatumRootCountBound (TwoGridPath.last m)
    (vectorCountBound R rank) (edgeMatrixCountBound R rank ^ (2 * m))

end ThetaLift

end
