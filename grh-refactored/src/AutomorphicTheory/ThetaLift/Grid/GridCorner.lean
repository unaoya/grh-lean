module

public import AutomorphicTheory.ThetaLift.Grid.Paths

/-!
# The corner of a turn in a grid path

## Relation to the literature
Source: undetermined.
-/

open Finset

@[expose] public section



namespace ThetaLift

/-- The nodes at a turn of a path. The old path has the edges `V' → W₁` and `Ṽ' → W₂`, the new one
has `W₁ → V` and `W₂ → Ṽ`. A node (`GridNode`) is a place `(z, a, b)` in one of the two grids, and
`ι` is the index set of its basis. The type `T` indexes what `Ṽ'` has beyond `V'` and
`Ṽ` beyond `V`: in the use off the diagonal it is empty, and on the diagonal it indexes one line.

The standard specialization was called `AdmissibleData.Corner`, since its nodes are the corners of the
square where the path turns. -/
structure GridCorner (ι : GridNode → Type) (B T : Type) where
  /-- The node `V'` that the turn removes. -/
  low : GridNode
  /-- The node `Ṽ' = V' ⊕ T`. -/
  lowExt : GridNode
  /-- The node `W₁`, kept by the turn and joined to `V'` and to `V`. -/
  fst : GridNode
  /-- The node `W₂`, kept by the turn and joined to `Ṽ'` and to `Ṽ`. -/
  snd : GridNode
  /-- The node `V` that the turn adds. -/
  high : GridNode
  /-- The node `Ṽ = V ⊕ T`. -/
  highExt : GridNode
  /-- The basis of `W₂` as it is numbered in the square. -/
  sndEquiv : B ≃ ι snd
  /-- The basis of `Ṽ'` is that of `V'` and `T`. -/
  lowEquiv : ι low ⊕ T ≃ ι lowExt
  /-- The basis of `Ṽ` is that of `V` and `T`. -/
  highEquiv : ι high ⊕ T ≃ ι highExt

namespace GridCorner

/-- The corner for a turn at `(a, b)` in grid `z`, with no extra line. The standard
specialization at the grid of the proof was called `AdmissibleData.innerCorner`. -/
abbrev offDiagonal (ι : GridNode → Type) (z : Bool) (a b : ℕ) :
    GridCorner ι (ι (z, a + 1, b)) Empty where
  low := (z, a, b)
  lowExt := (z, a, b)
  fst := (z, a, b + 1)
  snd := (z, a + 1, b)
  high := (z, a + 1, b + 1)
  highExt := (z, a + 1, b + 1)
  sndEquiv := .refl _
  lowEquiv := .sumEmpty _ Empty
  highEquiv := .sumEmpty _ Empty

variable {ι : GridNode → Type} {B T : Type} (c : GridCorner ι B T)

/-- Add the two incoming edges `(c.low, c.fst)` and `(c.lowExt, c.snd)`
to the preserved edges `w`. -/
abbrev oldEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.lowExt, c.snd) (insert (c.low, c.fst) w)

/-- Add the two outgoing edges `(c.fst, c.high)` and `(c.snd, c.highExt)`
to the preserved edges `w`. -/
abbrev newEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.snd, c.highExt) (insert (c.fst, c.high) w)

end GridCorner

end ThetaLift
