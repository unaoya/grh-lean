module

public import AutomorphicTheory.ThetaLift.Grid.CornerMatrices
public import KeyTheorems.Exchange.Squares.ColumnFourier
public import KeyTheorems.Exchange.Squares.InvertibleCompletions

/-!
# Changes of basis and matching at a grid turn

## Relation to the literature
Source: undetermined.
-/

open Exchange Function Matrix MatrixAlgebra

@[expose] public section

open ThetaLift

open Exchange

noncomputable section

namespace ThetaLift.GridCorner

section Matching

variable {R : Type} [CommRing R] [Fintype R]
    {ι : GridNode → Type} {B T : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (c : GridCorner ι B T)

/-- The column Fourier transform `H(v', y) = ∑ v, ψ(tr(v' v)) Ψ'(y, v)`, using the
matrices of `S` on the other edges of the grid. -/
def columnFourier (ψ : AddChar R ℂ) (Ψ' : GridEdgeTuple R ι → ℂ)
    (S : GridEdgeTuple R ι) (v' : Matrix T B R) (y : Matrix (ι c.fst ⊕ B) (ι c.low) R) : ℂ :=
  Exchange.lineColumnFourier ψ (fun y v ↦ Ψ' (c.oldTuple S y v)) v' y

/-- Evaluate the transform by summing over the columns of the line. -/
lemma columnFourier_apply (ψ : AddChar R ℂ) (Ψ' : GridEdgeTuple R ι → ℂ)
    (S : GridEdgeTuple R ι) (v' : Matrix T B R) (y : Matrix (ι c.fst ⊕ B) (ι c.low) R) :
    c.columnFourier ψ Ψ' S v' y =
      ∑ v : Matrix B T R, ψ (v' * v).trace * Ψ' (c.oldTuple S y v) :=
  Exchange.lineColumnFourier_apply ψ (fun y v ↦ Ψ' (c.oldTuple S y v)) v' y

variable [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]

/-- The datum on the new path obtained from the column Fourier transform on the old path.
For the given matching character `χ`, average the values
`χ (det γ) * H (firstCols ε γ)` over invertible matrices `γ` whose inverse has last rows
`c.newMatrix S`, ordered by `ε`, with `H = c.columnFourier ψ Ψ' S (c.newRow S)`.
An empty fibre gives zero.

The standard specialization `AdmissibleData.Corner.turned` used the matching character determined by
the two incoming edges. -/
def turned (χ : MulChar R ℂ) (ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B)
    (ψ : AddChar R ℂ) (Ψ' : GridEdgeTuple R ι → ℂ) (S : GridEdgeTuple R ι) : ℂ :=
  matchOf χ ε (c.columnFourier ψ Ψ' S (c.newRow S)) (c.newMatrix S)

end Matching

section ChangesOfBasis

variable {R : Type} [CommRing R] {ι : GridNode → Type} {B T : Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] [Fintype T] [DecidableEq T]
    (c : GridCorner ι B T)

/-- Replace the matrices at the removed nodes by `k` and its extension by the identity. -/
def updateLow (g : GridNodeFamily R ι) (k : GL (ι c.low) R) :
    GridNodeFamily R ι :=
  update (update g c.lowExt (blockInlGL c.lowEquiv k)) c.low k

/-- The updated family has value `k` at the removed node `c.low`. -/
lemma updateLow_low (g : GridNodeFamily R ι) (k : GL (ι c.low) R) :
    c.updateLow g k c.low = k := by
  simp [updateLow]

/-- At nodes other than the two removed nodes the family keeps its old value. -/
lemma updateLow_of_ne (g : GridNodeFamily R ι) (k : GL (ι c.low) R)
    {q : GridNode} (h_low : q ≠ c.low) (h_ext : q ≠ c.lowExt) :
    c.updateLow g k q = g q := by
  simp [updateLow, h_low, h_ext]

variable [Fintype B] [DecidableEq B]

/-- The element of a family at `W₂`, in the basis of the square. -/
abbrev sndGL (g : GridNodeFamily R ι) : GL B R :=
  reindexGL c.sndEquiv.symm (g c.snd)

/-- The element of a family on `W₁ ⊕ W₂`. -/
abbrev sumGL (g : GridNodeFamily R ι) : GL (ι c.fst ⊕ B) R :=
  blockGL (g c.fst, c.sndGL g)

end ChangesOfBasis

end ThetaLift.GridCorner
