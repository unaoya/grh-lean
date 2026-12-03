module

public import AutomorphicTheory.ThetaLift.Grid.GridCorner
public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData

/-!
# Reading and replacing the matrices at a grid corner

## Relation to the literature
Source: undetermined.
-/

open Function Matrix New.Data

@[expose] public section

namespace ThetaLift.GridCorner

variable {R : Type*} {ι : GridNode → Type} {B T : Type}
    (c : GridCorner ι B T)

variable (S : GridEdgeTuple R ι)

/-- The matrix `y : V' → W₁ ⊕ W₂` read on the old edges. -/
def oldMatrix : Matrix (ι c.fst ⊕ B) (ι c.low) R :=
  fromRows (S (c.low, c.fst)) ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₁

/-- The column `v : T → W₂` read on the old edge at `Ṽ'`. -/
def oldColumn : Matrix B T R :=
  ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₂

/-- The matrix `x : W₁ ⊕ W₂ → V` read on the new edges. -/
def newMatrix : Matrix (ι c.high) (ι c.fst ⊕ B) R :=
  fromCols (S (c.fst, c.high)) ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₁

/-- The row `v' : W₂ → T` read on the new edge at `Ṽ`. -/
def newRow : Matrix T B R :=
  ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₂

/-- The tuple with `y` and `v` on the old edges and the matrices of `S` elsewhere. -/
def oldTuple (y : Matrix (ι c.fst ⊕ B) (ι c.low) R)
    (v : Matrix B T R) : GridEdgeTuple R ι :=
  update (update S (c.low, c.fst) y.toRows₁) (c.lowExt, c.snd)
    ((fromCols y.toRows₂ v).submatrix c.sndEquiv.symm c.lowEquiv.symm)

/-- The tuple with `x` and `v'` on the new edges and the matrices of `S` elsewhere. -/
def newTuple (x : Matrix (ι c.high) (ι c.fst ⊕ B) R)
    (v' : Matrix T B R) : GridEdgeTuple R ι :=
  update (update S (c.fst, c.high) x.toCols₁) (c.snd, c.highExt)
    ((fromRows x.toCols₂ v').submatrix c.highEquiv.symm c.sndEquiv.symm)

/-- Reading the column on the incoming edge recovers the column placed there. -/
lemma oldColumn_oldTuple (y : Matrix (ι c.fst ⊕ B) (ι c.low) R) (v : Matrix B T R) :
    c.oldColumn (c.oldTuple S y v) = v := by
  simp [oldColumn, oldTuple]

/-- Reading the row on the outgoing edge recovers the row placed there. -/
lemma newRow_newTuple (x : Matrix (ι c.high) (ι c.fst ⊕ B) R) (v' : Matrix T B R) :
    c.newRow (c.newTuple S x v') = v' := by
  simp [newRow, newTuple]

variable {S} in
/-- The low edge at the first kept node receives the first row block. -/
lemma oldTuple_low (h : c.fst ≠ c.snd) (y : Matrix (ι c.fst ⊕ B) (ι c.low) R)
    (v : Matrix B T R) : c.oldTuple S y v (c.low, c.fst) = y.toRows₁ := by
  simp [oldTuple, h]

variable {S} in
/-- Reading the incoming matrix recovers the matrix placed on the two incoming edges. -/
lemma oldMatrix_oldTuple (h : c.fst ≠ c.snd) (y : Matrix (ι c.fst ⊕ B) (ι c.low) R)
    (v : Matrix B T R) : c.oldMatrix (c.oldTuple S y v) = y := by
  simp [oldMatrix, oldTuple, h]

variable {S} in
/-- Reading the outgoing matrix recovers the matrix placed on the two outgoing edges. -/
lemma newMatrix_newTuple (h : c.fst ≠ c.snd) (x : Matrix (ι c.high) (ι c.fst ⊕ B) R)
    (v' : Matrix T B R) : c.newMatrix (c.newTuple S x v') = x := by
  simp [newMatrix, newTuple, h]

end ThetaLift.GridCorner
