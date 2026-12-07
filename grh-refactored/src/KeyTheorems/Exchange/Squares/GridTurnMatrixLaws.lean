module

public import KeyTheorems.Exchange.Squares
public import KeyTheorems.Exchange.Squares.GridTurnConditions

/-!
# Matrix tuples and the Fourier transform at a grid turn

## Relation to the literature
Source: undetermined.
-/

open Exchange Finset Fintype Function Matrix MatrixAlgebra

@[expose] public section

open ThetaLift

open Exchange

noncomputable section

namespace ThetaLift.GridCorner

variable {R : Type} {ι : GridNode → Type} {B T : Type}
    {c : GridCorner ι B T} {w : Finset (GridNode × GridNode)}

section Tuples

variable {S : GridEdgeTuple R ι}
  (y : Matrix (ι c.fst ⊕ B) (ι c.low) R)
  (v : Matrix B T R)
  (x : Matrix (ι c.high) (ι c.fst ⊕ B) R)
  (v' : Matrix T B R)

namespace HasDisjointTurnEdges

lemma oldTuple_apply_of_mem (hc : c.HasDisjointTurnEdges w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.oldTuple S y v e = S e := by
  simp [GridCorner.oldTuple, ne_of_mem_of_not_mem he hc.lowExt_notMem, ne_of_mem_of_not_mem he hc.low_notMem]

lemma newTuple_apply_of_mem (hc : c.HasDisjointTurnEdges w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.newTuple S x v' e = S e := by
  simp [GridCorner.newTuple, ne_of_mem_of_not_mem he hc.highExt_notMem, ne_of_mem_of_not_mem he hc.high_notMem]

end HasDisjointTurnEdges

end Tuples

variable [CommRing R] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    {G : Subgroup (GridNodeFamily R ι)}
    {χ : GridNode × GridNode → MulChar R ℂ} {N : ℕ}
    {Ψ' : GridEdgeTuple R ι → ℂ}

namespace HasDisjointTurnEdges

section FiniteRing

variable [Fintype R]

/-- Let the corner `c` be a turn of a path whose other edges are `w`. A sum over
the tuples on the old edges is a sum over three things, put together by `oldTuple`: a tuple `S` on
the preserved edges `w`, a matrix `y` on the old edges and a matrix `v` of type `Matrix B T`. All
the matrices in the supported tuples are over `R`. -/
lemma sum_tuplesOn_oldEdges (hc : c.HasDisjointTurnEdges w) (F : GridEdgeTuple R ι → ℂ) :
    ∑ S ∈ gridTuplesOn R ι (c.oldEdges w), F S = ∑ S ∈ gridTuplesOn R ι w,
      ∑ y : Matrix (ι c.fst ⊕ B) (ι c.low) R,
        ∑ v : Matrix B T R, F (c.oldTuple S y v) := by
  rw [sum_gridTuplesOn_insert₂ hc.low_notMem hc.lowExt_notMem (by simp [hc.fst_ne_snd.symm])]
  refine sum_congr rfl fun S _ ↦ ?_
  -- `y` has the rows `y₁` and `y₂`, and the matrix at `Ṽ' → W₂` has the columns `y₂` and `v`.
  rw [sum_eq_sum_fromRows]
  refine sum_congr rfl fun y₁ _ ↦ ?_
  rw [← (reindex c.sndEquiv c.lowEquiv).sum_comp, sum_eq_sum_fromCols, sum_comm]
  simp [GridCorner.oldTuple]

/-- Let the corner `c` be a turn of a path whose other edges are `w`. A sum over
the tuples on the new edges is a sum over three things, put together by `newTuple`: a tuple `S` on
the preserved edges `w`, a matrix `v'` of type `Matrix T B` and a matrix `x` on the new edges. -/
lemma sum_tuplesOn_newEdges (hc : c.HasDisjointTurnEdges w) (F : GridEdgeTuple R ι → ℂ) :
    ∑ S ∈ gridTuplesOn R ι (c.newEdges w), F S = ∑ S ∈ gridTuplesOn R ι w,
      ∑ v' : Matrix T B R,
        ∑ x : Matrix (ι c.high) (ι c.fst ⊕ B) R,
          F (c.newTuple S x v') := by
  rw [sum_gridTuplesOn_insert₂ hc.high_notMem hc.highExt_notMem (by simp [hc.fst_ne_snd.symm])]
  refine sum_congr rfl fun S _ ↦ ?_
  -- `x` has the columns `x₁` and `x₂`, and the matrix at `W₂ → Ṽ` has the rows `x₂` and `v'`.
  rw [sum_comm (γ := Matrix T B R), sum_eq_sum_fromCols, eq_comm,
    sum_comm]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [← (reindex c.highEquiv c.sndEquiv).sum_comp, sum_eq_sum_fromRows]
  simp [GridCorner.newTuple]

end FiniteRing

end HasDisjointTurnEdges

namespace IsTurn

/-- Moving an old tuple by an admissible family and an action at the removed node
changes the old datum by the corresponding character factors. -/
lemma oldTuple_invariant (hc : c.IsTurn G χ w)
    (y : Matrix (ι c.fst ⊕ B) (ι c.low) R) (v : Matrix B T R)
    (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    {g : GridNodeFamily R ι} (hg : g ∈ G)
    (k : GL (ι c.low) R) (S : GridEdgeTuple R ι) :
    c.matchingCharacter χ k.val.det *
      χ (c.low, c.fst) (g c.fst).val.det *
      χ (c.lowExt, c.snd) (g c.snd).val.det * gridEdgeCharProd χ g w *
      Ψ' (c.oldTuple (gridTupleAction g S)
        ((c.sumGL g)⁻¹.val * y * k.val) ((c.sndGL g)⁻¹.val * v)) =
    Ψ' (c.oldTuple S y v) := by
  -- The updated family acts by `k` at `V'`, by `k ⊕ 1` at `Ṽ'`, and by `g` elsewhere.
  let g' := c.updateLow g k
  have hg' : g' ∈ G := (hc.updateLow_spec g hg k).1
  have h_ext : g' c.lowExt = blockInlGL c.lowEquiv k := (hc.updateLow_spec g hg k).2.2.1
  have h_low : g' c.low = k := c.updateLow_low g k
  have h_other (q : GridNode) (hq : q ≠ c.low) (hq_ext : q ≠ c.lowExt) : g' q = g q :=
    c.updateLow_of_ne g k hq hq_ext
  obtain ⟨h_fst, h_snd⟩ : g' c.fst = g c.fst ∧ g' c.snd = g c.snd := by
    simp [h_other, hc.ne_low_and_ne_lowExt]
  have h_w : ∀ e ∈ w, g' e.1 = g e.1 ∧ g' e.2 = g e.2 := by grind [→ hc.endpoints_notMem]
  have h_char : gridEdgeCharProd χ g' (c.oldEdges w) =
      c.matchingCharacter χ k.val.det *
      χ (c.low, c.fst) (g c.fst).val.det *
        χ (c.lowExt, c.snd) (g c.snd).val.det * gridEdgeCharProd χ g w := by
    simp +contextual [gridEdgeCharProd, matchingCharacter, hc.toHasDisjointTurnEdges.low_notMem, hc.toHasDisjointTurnEdges.lowExt_notMem, hc.fst_ne_snd.symm,
      h_low, h_ext, h_fst, h_snd, h_w, MulChar.inv_apply_eq_inv', field]
  -- Moving the tuple of `S, y, v` by `g'` moves `S`, `y` and `v` separately.
  have h_tuple :
      Ψ' (gridTupleAction g' (c.oldTuple S y v)) = Ψ' (c.oldTuple (gridTupleAction g S)
        ((c.sumGL g)⁻¹.val * y * k.val) ((c.sndGL g)⁻¹.val * v)) := by
    refine hΨ'.dependsOn fun e he ↦ ?_
    obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by simpa using he
    · -- On `Ṽ' → W₂` the equation holds entry by entry in the two blocks of columns.
      simp [gridTupleAction, GridCorner.oldTuple, h_ext, h_snd, ← Matrix.ext_iff, ← map_inv, Matrix.mul_apply,
        reindex_equiv c.sndEquiv, reindex_equiv c.lowEquiv, toRows₂, one_apply]
    · -- On `V' → W₁` it is the block `y₁` that moves.
      simp [gridTupleAction, c.oldTuple_low hc.fst_ne_snd, h_low, h_fst, ← Matrix.ext_iff, ← map_inv,
        Matrix.mul_apply, toRows₁]
    · simp [gridTupleAction, hc.toHasDisjointTurnEdges.oldTuple_apply_of_mem _ _ he, h_w e he]
  rw [← h_char, ← h_tuple]
  exact hΨ'.invariant g' hg' (c.oldTuple S y v)

omit [DecidableEq B] in
/-- On a nonzero old tuple, the rows and preserved matrices on vertical edges
have left inverses. -/
lemma hasLeftInv_of_oldTuple_ne_zero {S : GridEdgeTuple R ι} (hc : c.IsTurn G χ w)
    (y : Matrix (ι c.fst ⊕ B) (ι c.low) R) (v : Matrix B T R)
    (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    (h_ne : Ψ' (c.oldTuple S y v) ≠ 0) :
    (IsGridVerticalEdge c.low c.fst → HasLeftInv y.toRows₁) ∧
    (IsGridVerticalEdge c.lowExt c.snd → HasLeftInv y.toRows₂) ∧
    ∀ e ∈ w, IsGridVerticalEdge e.1 e.2 → HasLeftInv (S e) := by
  have h_inv : ∀ e ∈ c.oldEdges w, IsGridVerticalEdge e.1 e.2 → HasLeftInv (c.oldTuple S y v e) :=
    hΨ'.hasLeftInv _ h_ne
  refine ⟨fun h_vert ↦ ?_, fun h_vert ↦ ?_, fun e he h_vert ↦ ?_⟩
  · simpa [c.oldTuple_low hc.fst_ne_snd] using h_inv (c.low, c.fst) (by simp) h_vert
  · -- A left inverse of `(y₂ v)` has a left inverse of `y₂` as its upper block.
    obtain ⟨L, hL⟩ : HasLeftInv (c.oldTuple S y v (c.lowExt, c.snd)) := h_inv _ (by simp) h_vert
    refine ⟨L.submatrix (c.lowEquiv ∘ .inl) c.sndEquiv, Matrix.ext fun i j ↦ ?_⟩
    simpa [GridCorner.oldTuple, Matrix.mul_apply, reindex_equiv c.sndEquiv, one_apply] using
      congrFun₂ hL (c.lowEquiv (.inl i)) (c.lowEquiv (.inl j))
  · simpa [hc.toHasDisjointTurnEdges.oldTuple_apply_of_mem _ _ he] using h_inv e (by simp [he]) h_vert

section FiniteRing

variable [Fintype R]

section Turned

variable {ψ : AddChar R ℂ}

/-- The column Fourier transform of a path datum `Ψ'` on the old path depends on `S` only through
the matrices of the preserved edges `w`. -/
lemma columnFourier_congr {S S' : GridEdgeTuple R ι} (hc : c.IsTurn G χ w)
    (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ') (h_eq : ∀ e ∈ w, S e = S' e) :
    c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' := by
  funext v' y
  simp only [GridCorner.columnFourier_apply]
  refine sum_congr rfl fun v _ ↦ congrArg _ (hΨ'.dependsOn fun e he ↦ ?_)
  -- The tuples of `S, y, v` and of `S', y, v` agree on every old edge.
  obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by simpa using he
  · simp [GridCorner.oldTuple]
  · simp [c.oldTuple_low hc.fst_ne_snd]
  · simp [hc.toHasDisjointTurnEdges.oldTuple_apply_of_mem _ _ he, h_eq e he]

/-- Let the corner be a turn and `Ψ'` a path datum on the old path, let `g` be an admissible family
and let `k` be an invertible matrix at the removed node `c.low`. Then moving `S` by `g`, replacing
`v'` by `v' * c.sndGL g` and `y` by `(c.sumGL g)⁻¹ * y * k` changes the column Fourier transform
only by the characters of the edges at the determinants. -/
lemma columnFourier_tupleAction (hc : c.IsTurn G χ w)
    (y : Matrix (ι c.fst ⊕ B) (ι c.low) R)
    (v' : Matrix T B R) (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    {g : GridNodeFamily R ι} (hg : g ∈ G)
    (k : GL (ι c.low) R) (S : GridEdgeTuple R ι) :
    c.matchingCharacter χ k.val.det *
      χ (c.low, c.fst) (g c.fst).val.det *
      χ (c.lowExt, c.snd) (g c.snd).val.det * gridEdgeCharProd χ g w *
      c.columnFourier ψ Ψ' (gridTupleAction g S) (v' * (c.sndGL g).val)
        ((c.sumGL g)⁻¹.val * y * k.val) =
    c.columnFourier ψ Ψ' S v' y := by
  rw [GridCorner.columnFourier_apply, GridCorner.columnFourier_apply,
    ← (mul_right_injective_of_invertible (c.sndGL g)⁻¹.val).bijective_of_finite.sum_comp, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have h_cancel : v' * (c.sndGL g).val * ((c.sndGL g)⁻¹.val * v) = v' * v := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ v, Units.mul_inv, Matrix.one_mul]
  rw [h_cancel, mul_left_comm, hc.oldTuple_invariant y v hΨ' hg k S]

/-- If the column Fourier transform of a path datum `Ψ'` on the old path is nonzero at `(v', y)`,
then the blocks of rows of `y` that lie on vertical edges, and the matrices of `S` on the vertical
edges in `w`, have left inverses. -/
lemma hasLeftInv_of_columnFourier_ne_zero {S : GridEdgeTuple R ι} (hc : c.IsTurn G χ w)
    (y : Matrix (ι c.fst ⊕ B) (ι c.low) R)
    (v' : Matrix T B R) (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    (h_ne : c.columnFourier ψ Ψ' S v' y ≠ 0) :
    (IsGridVerticalEdge c.low c.fst → HasLeftInv y.toRows₁) ∧
    (IsGridVerticalEdge c.lowExt c.snd → HasLeftInv y.toRows₂) ∧
    ∀ e ∈ w, IsGridVerticalEdge e.1 e.2 → HasLeftInv (S e) := by
  rw [GridCorner.columnFourier_apply] at h_ne
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h_ne
  exact hc.hasLeftInv_of_oldTuple_ne_zero y v hΨ' (right_ne_zero_of_mul hv)

end Turned

end FiniteRing

/-- An admissible family `g` moves the row `v'` read on the new edge at `Ṽ` only through its
element at `W₂`. -/
lemma newRow_tupleAction (hc : c.IsTurn G χ w) {g : GridNodeFamily R ι} (hg : g ∈ G)
    (S : GridEdgeTuple R ι) : c.newRow (gridTupleAction g S) = c.newRow S * (c.sndGL g).val := by
  -- Entry by entry, as `g` fixes the line at `Ṽ`.
  ext i j
  simp [GridCorner.newRow, gridTupleAction, hc.apply_highExt g hg, ← map_inv, Matrix.mul_apply,
    reindex_equiv c.sndEquiv, reindex_equiv c.highEquiv, toRows₂, one_apply]

/-- Let the corner `c` be a turn (`hc`). An admissible family `g` acts on tuples by `gridTupleAction`.
This moves the matrix `c.newMatrix S` read on the new edges on the left by `(g c.high)⁻¹`, the
inverse of its element at the node `V = c.high`. It moves it on the right by `c.sumGL g`, its
element on `W₁ ⊕ W₂`. -/
lemma newMatrix_tupleAction (hc : c.IsTurn G χ w) {g : GridNodeFamily R ι} (hg : g ∈ G)
    (S : GridEdgeTuple R ι) :
    c.newMatrix (gridTupleAction g S) = (g c.high)⁻¹.val * (c.newMatrix S * (c.sumGL g).val) := by
  -- Entry by entry, in the columns of `W₁` and in those of `W₂`.
  rw [← Matrix.mul_assoc]
  ext i (j | j) <;> simp [GridCorner.newMatrix, gridTupleAction, hc.apply_highExt g hg, ← map_inv, toRows₁,
    Matrix.mul_apply, reindex_equiv c.sndEquiv, reindex_equiv c.highEquiv]

end IsTurn

end ThetaLift.GridCorner
