module

public import KeyTheorems.Exchange.Squares.GridTurnMatrixLaws
public import Representations.DiscreteSeries.YoungDiagram.General.GridIndices

/-!
# Matching and transferring path data across a grid turn

## Relation to the literature
Source: undetermined.
-/

open DiscreteSeries Exchange Finset Fintype Function Matrix MatrixAlgebra

@[expose] public section

open ThetaLift

open Exchange

noncomputable section

namespace ThetaLift.GridCorner

variable {R : Type} [CommRing R] [Fintype R] {ι : GridNode → Type} {B T : Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] [Fintype T] [DecidableEq T]
    {c : GridCorner ι B T} {G : Subgroup (GridNodeFamily R ι)}
    {χ : GridNode × GridNode → MulChar R ℂ} {w : Finset (GridNode × GridNode)} {N : ℕ}
    {Ψ' : GridEdgeTuple R ι → ℂ}

variable [Fintype B] [DecidableEq B]

namespace IsTurn

section Turned

variable {ψ : AddChar R ℂ}

variable (split : ValuationPairOps (⊤ : Subring R))

include split

/-- Let the corner `c` be a turn (`hc`), `Ψ'` a path datum on the old edges (`hΨ'`) and `v'` a
matrix. Then the function `matchOf` of the column Fourier transform `c.columnFourier ψ Ψ' S v'` is
matched with this transform for the character `c.matchingCharacter χ`. -/
lemma areMatched_columnFourier (hc : c.IsTurn G χ w) (v' : Matrix T B R)
    (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    (ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B) (S : GridEdgeTuple R ι) :
    AreMatched ⊤ ε (c.matchingCharacter χ) (matchOf (c.matchingCharacter χ) ε (c.columnFourier ψ Ψ' S v'))
      (c.columnFourier ψ Ψ' S v') := by
  refine areMatched_matchOf (fun y hy ↦ ?_) fun y k ↦ ?_
  · -- The support condition: one of the blocks of `y` lies on a vertical edge.
    obtain ⟨h_fst, h_snd, -⟩ := hc.hasLeftInv_of_columnFourier_ne_zero y v' hΨ' hy
    exact exists_eq_firstCols split.isValuationPair ε (by grind [hc.vertical]) (some split)
  · -- The character condition: invariance under the identity family, with `k` at `V'`.
    simpa [gridTupleAction_one, gridEdgeCharProd, ← Prod.one_eq_mk] using
      hc.columnFourier_tupleAction y v' hΨ' (g := 1)
        G.one_mem k S

/-- Let the corner `c` be a turn and `Ψ'` a path datum on the old path. The turned datum
`c.turned (c.matchingCharacter χ) ε ψ Ψ'` is the match of the Fourier transform of `Ψ'` in the column of the line, read on
the new edges; `ε` is the bijection between the indices of the removed and added nodes and those of
the two kept nodes. It is fixed by the action of an admissible family `g` up to `gridEdgeCharProd χ g` of
the edges of the new path: the product over the edges `(p, q)` of their characters at
`det (g q) / det (g p)`. -/
lemma turned_tupleAction (hc : c.IsTurn G χ w) (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    (ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B)
    {g : GridNodeFamily R ι} (hg : g ∈ G) (S : GridEdgeTuple R ι) :
    gridEdgeCharProd χ g (c.newEdges w) * c.turned (c.matchingCharacter χ) ε ψ Ψ' (gridTupleAction g S) =
      c.turned (c.matchingCharacter χ) ε ψ Ψ' S := by
  classical
  -- The match commutes with the action at `W₁ ⊕ W₂` and transforms by `χ⁻¹` at `V`.
  let H := c.columnFourier ψ Ψ' (gridTupleAction g S) (c.newRow S * (c.sndGL g).val)
  let Φ := matchOf (c.matchingCharacter χ) ε H
  have h_moved : AreMatched ⊤ ε (c.matchingCharacter χ) Φ H := hc.areMatched_columnFourier (split := split) _ hΨ' ε _
  let a : ℂ :=
    χ (c.low, c.fst) (g c.fst).val.det *
    χ (c.lowExt, c.snd) (g c.snd).val.det * gridEdgeCharProd χ g w
  have h_fourier :
      c.columnFourier ψ Ψ' S (c.newRow S) = fun y ↦ a * H ((c.sumGL g)⁻¹.val * y) := by
    funext y
    simpa [a, H] using (hc.columnFourier_tupleAction y (c.newRow S) hΨ' hg 1 S).symm
  have h_translate : AreMatched ⊤ ε (c.matchingCharacter χ)
      (fun x ↦ a * c.matchingCharacter χ (c.sumGL g).val.det * Φ (x * (c.sumGL g).val))
      (c.columnFourier ψ Ψ' S (c.newRow S)) := by
    simpa only [h_fourier] using h_moved.translate a (c.sumGL g)
  have h_sum : c.turned (c.matchingCharacter χ) ε ψ Ψ' S =
      a * c.matchingCharacter χ (c.sumGL g).val.det * Φ (c.newMatrix S * (c.sumGL g).val) := by
    rw [GridCorner.turned, (hc.areMatched_columnFourier (split := split) (c.newRow S) hΨ' ε S).unique h_translate]
  have h_value : c.turned (c.matchingCharacter χ) ε ψ Ψ' (gridTupleAction g S) =
      c.matchingCharacter χ (g c.high).val.det * Φ (c.newMatrix S * (c.sumGL g).val) := by
    rw [GridCorner.turned, hc.newRow_tupleAction hg, hc.newMatrix_tupleAction hg]
    refine (h_moved.left_mul (g := g c.high) (by simp [mem_intGL])).symm.trans ?_
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  -- Opposite edges have the same character.
  have h_char : gridEdgeCharProd χ g (c.newEdges w) * c.matchingCharacter χ (g c.high).val.det =
      a * c.matchingCharacter χ (c.sumGL g).val.det := by
    simp [a, gridEdgeCharProd, matchingCharacter, hc.toHasDisjointTurnEdges.high_notMem, hc.toHasDisjointTurnEdges.highExt_notMem, hc.fst_ne_snd.symm,
      hc.edgeChar_fst, hc.edgeChar_snd, hc.apply_highExt g hg, MulChar.inv_apply_eq_inv']
    field [MulChar.apply_eq_zero_iff]
  rw [h_value, ← mul_assoc, h_char, h_sum]

/-! ### The turned datum and the sum over a square -/

/-- Every invertible completion of the new rows gives the same value of the turned datum. -/
lemma turned_eq_of_mem_lastRowsFibre {S : GridEdgeTuple R ι} (hc : c.IsTurn G χ w)
    (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    {ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B}
    {γ : GL (ι c.fst ⊕ B) R}
    (hγ : γ ∈ lastRowsFibre ε (c.newMatrix S)) :
    c.turned (c.matchingCharacter χ) ε ψ Ψ' S =
      c.matchingCharacter χ γ.val.det * c.columnFourier ψ Ψ' S (c.newRow S) (firstCols ε γ) := by
  have h_match := hc.areMatched_columnFourier (split := split) (ψ := ψ) (c.newRow S) hΨ' ε S
  rw [GridCorner.turned, (mem_lastRowsFibre.1 hγ).symm, h_match.apply_eq γ (by simp [mem_intGL])]

/-- Let the corner be a turn, `Ψ'` a path datum on the old path and `ε` the bijection between the
indices of the removed and added nodes and those of the two kept nodes, for which the turned datum
is formed. Where this datum is nonzero at `S`, the matrices of `S` on the vertical edges of the new
path have left inverses, as a path datum on the new path requires. -/
lemma hasLeftInv_of_turned_ne_zero {S : GridEdgeTuple R ι} (hc : c.IsTurn G χ w)
    (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    (ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B)
    (hS : c.turned (c.matchingCharacter χ) ε ψ Ψ' S ≠ 0) :
    ∀ e ∈ c.newEdges w, IsGridVerticalEdge e.1 e.2 → HasLeftInv (S e) := by
  obtain ⟨γ, hγ⟩ := lastRowsFibre_nonempty_of_matchOf_ne_zero
    (show matchOf (c.matchingCharacter χ) ε (c.columnFourier ψ Ψ' S (c.newRow S)) (c.newMatrix S) ≠ 0 from hS)
  have hx := (mem_lastRowsFibre.1 hγ).symm
  have h_value := hc.turned_eq_of_mem_lastRowsFibre (split := split) (S := S) (ψ := ψ) hΨ' hγ
  obtain ⟨h_fst, h_snd, h_w⟩ := hc.hasLeftInv_of_columnFourier_ne_zero (firstCols ε γ)
    (c.newRow S) hΨ' (right_ne_zero_of_mul (h_value.symm.trans_ne hS))
  obtain ⟨h_cols₂, h_cols₁⟩ :
      (HasLeftInv (firstCols ε γ).toRows₁ → HasLeftInv (c.newMatrix S).toCols₂) ∧
      (HasLeftInv (firstCols ε γ).toRows₂ → HasLeftInv (c.newMatrix S).toCols₁) := by
    simpa only [hx] using hasLeftInv_toCols_of_hasLeftInv_toRows ε γ
  -- A vertical new edge is opposite to a vertical old edge.
  have h_opp₁ : IsGridVerticalEdge c.fst c.high → IsGridVerticalEdge c.lowExt c.snd := by
    grind [hc.vertical]
  have h_opp₂ : IsGridVerticalEdge c.snd c.highExt → IsGridVerticalEdge c.low c.fst := by
    grind [hc.vertical]
  simp only [mem_insert, forall_eq_or_imp]
  refine ⟨fun h_vert ↦ ?_, fun h_vert ↦ ?_, h_w⟩
  · -- The matrix `(x₂; v')` is split injective where `x₂` is.
    obtain ⟨L, hL⟩ : HasLeftInv (c.newMatrix S).toCols₂ := h_cols₂ (h_fst (h_opp₂ h_vert))
    refine ⟨(fromCols L 0).submatrix c.sndEquiv.symm c.highEquiv.symm, ?_⟩
    simpa [GridCorner.newMatrix, ← Matrix.ext_iff, Matrix.mul_apply, reindex_equiv c.sndEquiv,
      reindex_equiv c.highEquiv, toRows₁, one_apply] using hL
  · simpa [GridCorner.newMatrix] using h_cols₁ (h_snd (h_opp₁ h_vert))

/-- Let the corner `c` be a turn (`hc`) and `Ψ'` a path datum (`IsGridPathDatum`) on the old edges,
whose values are sums of at most `N` roots of unity. Then each value `c.turned (c.matchingCharacter χ) ε ψ Ψ' S` of the
datum on the new path is a sum of roots of unity, at most `N` times the number of matrices in
`Matrix B T` over the residue ring. -/
lemma isSumOfRootsOfUnity_turned (hc : c.IsTurn G χ w) (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    (ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B) (S : GridEdgeTuple R ι) :
    IsSumOfRootsOfUnity (card (Matrix B T R) * N)
      (c.turned (c.matchingCharacter χ) ε ψ Ψ' S) := by
  by_cases hS : c.turned (c.matchingCharacter χ) ε ψ Ψ' S = 0
  · simpa only [hS] using IsSumOfRootsOfUnity.zero
  obtain ⟨γ, hγ⟩ := lastRowsFibre_nonempty_of_matchOf_ne_zero
    (show matchOf (c.matchingCharacter χ) ε (c.columnFourier ψ Ψ' S (c.newRow S)) (c.newMatrix S) ≠ 0 from hS)
  have h_value := hc.turned_eq_of_mem_lastRowsFibre (split := split) (S := S) (ψ := ψ) hΨ' hγ
  have h_char : IsOfFinOrder (c.matchingCharacter χ γ.val.det) :=
    (c.matchingCharacter χ).isOfFinOrder (isUnits_det_units γ).isOfFinOrder
  have h_psi (r : R) : IsOfFinOrder (ψ r) :=
    ψ.toMonoidHom.isOfFinOrder (isMulTorsion_of_finite _)
  rw [h_value, GridCorner.columnFourier_apply]
  exact .mul_left (.sum fun v ↦ (hΨ'.isSumOfRootsOfUnity _).mul_left (h_psi _)) h_char

end Turned

/-- Turning a path datum: let the corner be a turn and let `Ψ'` be a path datum on the old path,
with at most `N` roots of unity in a value. Hold fixed the matrices of the preserved edges and take
the Fourier transform of `Ψ'` in the column of the line (`columnFourier`). For each row `v'` the
match of the transform is `Ψ(·, v')` for a path datum `Ψ` on the new path, and the bound for the
number of roots of unity in a value is multiplied by the number of column matrices `v`. -/
theorem isGridPathDatum_turned (hc : c.IsTurn G χ w) (split : ValuationPairOps (⊤ : Subring R))
    (hΨ' : IsGridPathDatum G χ N (c.oldEdges w) Ψ')
    (ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B)
    (ψ : AddChar R ℂ) :
    let Ψ := c.turned (c.matchingCharacter χ) ε ψ Ψ'
    IsGridPathDatum G χ (card (Matrix B T R) * N) (c.newEdges w) Ψ ∧
      ∀ (S : GridEdgeTuple R ι) (v' : Matrix T B R),
        AreMatched ⊤ ε (c.matchingCharacter χ)
          (fun x : Matrix (ι c.high) (ι c.fst ⊕ B) R ↦
            Ψ (c.newTuple S x v'))
          (c.columnFourier ψ Ψ' S v') := by
  -- The datum is the turned one; it depends only on the matrices of the new edges.
  have h_dep : DependsOn (c.turned (c.matchingCharacter χ) ε ψ Ψ') (c.newEdges w : Set (GridNode × GridNode)) := by
    intro S S' h_agree
    have h_fourier : c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' :=
      hc.columnFourier_congr hΨ' fun e he ↦ h_agree e (by simp [he])
    simp only [GridCorner.turned, GridCorner.newRow, GridCorner.newMatrix, h_agree (c.snd, c.highExt) (by simp),
      h_agree (c.fst, c.high) (by simp), h_fourier]
  refine ⟨⟨h_dep, fun g hg ↦ hc.turned_tupleAction (split := split) hΨ' ε hg,
    fun S ↦ hc.hasLeftInv_of_turned_ne_zero (split := split) hΨ' ε, hc.isSumOfRootsOfUnity_turned (split := split) hΨ' ε⟩,
    fun S v' ↦ ?_⟩
  have h_turned : (fun x ↦ c.turned (c.matchingCharacter χ) ε ψ Ψ' (c.newTuple S x v')) =
      matchOf (c.matchingCharacter χ) ε (c.columnFourier ψ Ψ' S v') := by
    funext x
    rw [GridCorner.turned, GridCorner.newRow_newTuple, c.newMatrix_newTuple hc.fst_ne_snd,
      hc.columnFourier_congr hΨ' fun e he ↦ hc.toHasDisjointTurnEdges.newTuple_apply_of_mem x v' he]
  simpa only [h_turned] using hc.areMatched_columnFourier (split := split) v' hΨ' ε S

end IsTurn

namespace HasDisjointTurnEdges

/-- In the sum over `c.oldEdges w`, weight each old tuple by `Ψ' S` and sum the terms
`ψ (v' * c.oldColumn S).trace * L' (f S v') (c.oldMatrix S)` over rows `v'`.
The square law gives `C` times the sum of
`Ψ S * L (f S (c.newRow S)) (c.newMatrix S)` over `c.newEdges w`.
The index `f S v'` reads the preserved edges `w` and the row `v'`. -/
lemma sum_eq_of_squareLaw (hc : c.HasDisjointTurnEdges w) {Ψ : GridEdgeTuple R ι → ℂ}
    {χ : MulChar R ℂ} {ψ : AddChar R ℂ}
    {ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B}
    (h_match : ∀ (S : GridEdgeTuple R ι) (v' : Matrix T B R),
      AreMatched ⊤ ε χ
        (fun x : Matrix (ι c.high) (ι c.fst ⊕ B) R ↦
          Ψ (c.newTuple S x v'))
        (c.columnFourier ψ Ψ' S v'))
    {J : Type} {C : ℂ}
    {L : J → Matrix (ι c.high) (ι c.fst ⊕ B) R → ℂ}
    {L' : J → Matrix (ι c.fst ⊕ B) (ι c.low) R → ℂ}
    (h_law : ∀ i : J, SquareLaw χ ε C (L i) (L' i))
    {f : GridEdgeTuple R ι → Matrix T B R → J} (hf : DependsOn f w) :
    ∑ S ∈ gridTuplesOn R ι (c.oldEdges w), Ψ' S *
        ∑ v' : Matrix T B R,
          ψ (v' * c.oldColumn S).trace * L' (f S v') (c.oldMatrix S) =
      C * ∑ S ∈ gridTuplesOn R ι (c.newEdges w), Ψ S * L (f S (c.newRow S)) (c.newMatrix S) := by
  rw [hc.sum_tuplesOn_oldEdges, hc.sum_tuplesOn_newEdges, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  -- The index does not see the matrices on the sides of the square.
  have h_old (y : Matrix (ι c.fst ⊕ B) (ι c.low) R)
      (v : Matrix B T R) : f (c.oldTuple S y v) = f S :=
    hf fun _ ↦ hc.oldTuple_apply_of_mem y v
  have h_new (x : Matrix (ι c.high) (ι c.fst ⊕ B) R)
      (v' : Matrix T B R) : f (c.newTuple S x v') = f S :=
    hf fun _ ↦ hc.newTuple_apply_of_mem x v'
  simp only [h_old, c.oldMatrix_oldTuple hc.fst_ne_snd, GridCorner.oldColumn_oldTuple,
    h_new, GridCorner.newRow_newTuple, c.newMatrix_newTuple hc.fst_ne_snd]
  exact Exchange.sum_eq_of_squareLaw_and_lineColumnFourier ε χ ψ
    (Ψ := fun x v' ↦ Ψ (c.newTuple S x v'))
    (Ψ' := fun y v ↦ Ψ' (c.oldTuple S y v))
    (f S) (h_match S) h_law

/-- Transport a form by the old or new corner map and apply the functional determined by
the remaining edges and the added row. Both paths give the same weighted sum up to `C`. -/
theorem sum_eq_of_transported_forms
    (hc : c.HasDisjointTurnEdges w)
    {U V : Type} [AddCommGroup V] [Module ℂ V]
    {χ : MulChar R ℂ} {ψ : AddChar R ℂ} {C : ℂ}
    {ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B}
    {Ψ Ψ' : GridEdgeTuple R ι → ℂ}
    (first : GridEdgeTuple R ι → U)
    (last : GridEdgeTuple R ι → Matrix T B R → V →ₗ[ℂ] ℂ)
    (newMove : Matrix (ι c.high) (ι c.fst ⊕ B) R → U → V)
    (oldMove : Matrix (ι c.fst ⊕ B) (ι c.low) R → U → V)
    (h_first : DependsOn first w) (h_last : DependsOn last w)
    (h_match : ∀ S v', AreMatched ⊤ ε χ
      (fun X ↦ Ψ (c.newTuple S X v')) (c.columnFourier ψ Ψ' S v'))
    (h_law : ∀ f (l : V →ₗ[ℂ] ℂ), SquareLaw χ ε C
      (fun X ↦ l (newMove X f)) (fun Y ↦ l (oldMove Y f))) :
    ∑ S ∈ gridTuplesOn R ι (c.oldEdges w), Ψ' S * ∑ v',
        ψ (v' * c.oldColumn S).trace * last S v' (oldMove (c.oldMatrix S) (first S)) =
      C * ∑ S ∈ gridTuplesOn R ι (c.newEdges w),
        Ψ S * last S (c.newRow S) (newMove (c.newMatrix S) (first S)) := by
  refine hc.sum_eq_of_squareLaw (J := U × (V →ₗ[ℂ] ℂ))
    (L := fun i X ↦ i.2 (newMove X i.1)) (L' := fun i Y ↦ i.2 (oldMove Y i.1))
    (f := fun S v' ↦ (first S, last S v')) h_match (fun i ↦ h_law i.1 i.2) ?_
  intro S S' h
  funext v'
  exact Prod.ext (h_first h) (congrFun (h_last h) v')

end HasDisjointTurnEdges

namespace IsTurn

/-- Apply the square law with the matching character of a turn. -/
lemma sum_eq_of_squareLaw (hc : c.IsTurn G χ w) {Ψ : GridEdgeTuple R ι → ℂ}
    {ψ : AddChar R ℂ}
    {ε : ι c.low ⊕ ι c.high ≃ ι c.fst ⊕ B}
    (h_match : ∀ (S : GridEdgeTuple R ι) (v' : Matrix T B R),
      AreMatched ⊤ ε (c.matchingCharacter χ)
        (fun x : Matrix (ι c.high) (ι c.fst ⊕ B) R ↦
          Ψ (c.newTuple S x v'))
        (c.columnFourier ψ Ψ' S v'))
    {J : Type} {C : ℂ}
    {L : J → Matrix (ι c.high) (ι c.fst ⊕ B) R → ℂ}
    {L' : J → Matrix (ι c.fst ⊕ B) (ι c.low) R → ℂ}
    (h_law : ∀ i : J, SquareLaw (c.matchingCharacter χ) ε C (L i) (L' i))
    {f : GridEdgeTuple R ι → Matrix T B R → J} (hf : DependsOn f w) :
    ∑ S ∈ gridTuplesOn R ι (c.oldEdges w), Ψ' S *
        ∑ v' : Matrix T B R,
          ψ (v' * c.oldColumn S).trace * L' (f S v') (c.oldMatrix S) =
      C * ∑ S ∈ gridTuplesOn R ι (c.newEdges w), Ψ S * L (f S (c.newRow S)) (c.newMatrix S) :=
  hc.toHasDisjointTurnEdges.sum_eq_of_squareLaw h_match h_law hf

/-- If the column pairing is the Fourier sum of the row pairings, the square law transfers the
column period sum to the row period sum, with the two factors from these identities. -/
lemma periodSum_eq_of_columnFourier_and_squareLaw
    {corner : GridCorner ι B T} (hc : corner.IsTurn G χ w)
    {Ψ Ψ' : GridEdgeTuple R ι → ℂ} {ψ : AddChar R ℂ}
    {σ : ι corner.low ⊕ ι corner.high ≃ ι corner.fst ⊕ B}
    {J : Type} {c C : ℂ}
    {L : J → Matrix (ι corner.high) (ι corner.fst ⊕ B) R → ℂ}
    {L' : J → Matrix (ι corner.fst ⊕ B) (ι corner.low) R → ℂ}
    {f : GridEdgeTuple R ι → Matrix T B R → J}
    {columnValue : GridEdgeTuple R ι → ℂ}
    (h_column : ∀ S, columnValue S = c * ∑ v',
      ψ (v' * corner.oldColumn S).trace * L' (f S v') (corner.oldMatrix S))
    (h_law : ∀ i, SquareLaw (corner.matchingCharacter χ) σ C (L i) (L' i))
    (h_match : ∀ S v', AreMatched ⊤ σ (corner.matchingCharacter χ)
      (fun X ↦ Ψ (corner.newTuple S X v')) (corner.columnFourier ψ Ψ' S v'))
    (hf : DependsOn f w) :
    ∑ S ∈ gridTuplesOn R ι (corner.oldEdges w), Ψ' S * columnValue S =
      c * (C * ∑ S ∈ gridTuplesOn R ι (corner.newEdges w),
        Ψ S * L (f S (corner.newRow S)) (corner.newMatrix S)) := by
  rw [← hc.sum_eq_of_squareLaw h_match h_law hf, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [h_column, mul_left_comm]

end IsTurn

end ThetaLift.GridCorner
