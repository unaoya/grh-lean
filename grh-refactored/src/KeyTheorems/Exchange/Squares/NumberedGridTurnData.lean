module

public import AutomorphicTheory.ThetaLift.PathPeriods.GridPeriodTransfer
public import AutomorphicTheory.ThetaLift.Grid.SquareNumbering
public import KeyTheorems.Exchange.Squares.GridTurnConditions

/-!
# The data on the two grids after a numbered turn

## Relation to the literature
Source: undetermined.
-/

open DiscreteSeries

@[expose] public section

noncomputable section

namespace ThetaLift

namespace GridCorner

/-- A numbering that matches the removed and added vertices with the two kept vertices. -/
abbrev OppositeVerticesEquiv {ι : GridNode → Type} {B T : Type} (c : GridCorner ι B T) :=
  ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B

end GridCorner

section ResidueRing

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] [Fintype R] {r : ℕ}

/-- Carry data round an off-diagonal corner, where the added line is empty and the
additive character is trivial. -/
def offDiagonalTurnDatum (number : I ≃ Fin r) (t : ℕ) (z : Bool) (a b : ℕ)
    (χ : GridNode × GridNode → MulChar R ℂ)
    (Ψ : GridEdgeTuple R (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :
    GridEdgeTuple R (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ :=
  let c := GridCorner.offDiagonal (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) z a b
  c.turned (c.matchingCharacter χ) (gridSquareEquivAt number t z a b) 1 Ψ

end ResidueRing

/-- Carry data round a diagonal corner, with the given additive character for the
Fourier transform in the column of the extra line. -/
def diagonalTurnDatum {R : Type} [CommRing R] [Fintype R] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] {B : Type} [Fintype B] [DecidableEq B]
    (c : GridCorner ι B Unit) (ε : c.OppositeVerticesEquiv)
    (χ : GridNode × GridNode → MulChar R ℂ) (ψ : AddChar R ℂ)
    (Ψ : GridEdgeTuple R ι → ℂ) : GridEdgeTuple R ι → ℂ :=
  c.turned (c.matchingCharacter χ) ε ψ Ψ

/-- Carry a family of grid data through the turn at `s`. The coefficients and
characters belong to the residue ring of each member of the family. -/
def numberedGridTurnDatum {I Θ : Type} [Fintype I] [DecidableEq I]
    {R : Θ → Type} [∀ θ, CommRing (R θ)] [∀ θ, Fintype (R θ)] {r : ℕ}
    (number : I ≃ Fin r) (t : ℕ)
    (diagonalCorner : ∀ j : ℕ, GridCorner (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2)
      (GridNodeIndex I t false (j + 1) j) Unit)
    (diagonalNumbering : ∀ j, (diagonalCorner j).OppositeVerticesEquiv)
    (χ : ∀ θ, GridNode × GridNode → MulChar (R θ) ℂ) (ψ : ℕ → ∀ θ, AddChar (R θ) ℂ)
    (s : ℕ × ℕ) :
    (∀ θ, GridEdgeTuple (R θ) (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) →
    (∀ θ, GridEdgeTuple (R θ) (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :=
  gridTurnTransform
    (fun z a b Ψ θ ↦ offDiagonalTurnDatum number t z a b (χ θ) (Ψ θ))
    (fun j Ψ θ ↦ diagonalTurnDatum (diagonalCorner j) (diagonalNumbering j) (χ θ) (ψ j θ) (Ψ θ))
    s

end ThetaLift
