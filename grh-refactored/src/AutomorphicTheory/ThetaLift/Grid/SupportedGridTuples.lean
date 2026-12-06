module

public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData
public import Mathlib.Data.Finset.Update
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic

/-!
# Finite sets of grid edge tuples

Tuples supported on a chosen set of edges are obtained by extending the matrices on those edges
by zero. A sum over these tuples splits into independent matrix sums on disjoint edge sets.
Changes of basis at the nodes permute the supported tuples.

## Relation to the literature
Source: known.
-/

open Finset Function Matrix

@[expose] public section



namespace ThetaLift

section Supported

variable {R : Type*} [Zero R] [Fintype R] {ι : GridNode → Type*}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- The tuples of matrices, one for each edge in `w`, extended by zero to the other pairs. -/
def gridTuplesOn (R : Type*) [Zero R] [Fintype R] (ι : GridNode → Type*)
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] (w : Finset (GridNode × GridNode)) : Finset (GridEdgeTuple R ι) :=
  univ.map ⟨updateFinset (0 : GridEdgeTuple R ι) w, by
    intro x y h
    simpa only [restrict_updateFinset] using congrArg (fun S : GridEdgeTuple R ι ↦ w.restrict S) h⟩

variable {w : Finset (GridNode × GridNode)} {S : GridEdgeTuple R ι}

lemma mem_gridTuplesOn : S ∈ gridTuplesOn R ι w ↔ ∀ e : GridNode × GridNode, e ∉ w → S e = 0 := by
  simp only [gridTuplesOn, mem_map, mem_univ, true_and]
  refine ⟨?_, fun hS ↦ ⟨fun e ↦ S e, funext fun e ↦ ?_⟩⟩
  · rintro ⟨x, rfl⟩ e he
    change updateFinset (0 : GridEdgeTuple R ι) w x e = 0
    simp [updateFinset, he]
  · change updateFinset (0 : GridEdgeTuple R ι) w (fun e ↦ S e) e = S e
    by_cases he : e ∈ w <;> simp [updateFinset, he, hS e]

lemma gridTuplesOn_empty : gridTuplesOn R ι ∅ = {0} := by
  ext S
  simp [mem_gridTuplesOn, funext_iff]

/-- Summing over zero-extended edge tuples on `w` is summing over the matrix at each edge of `w`. -/
lemma sum_gridTuplesOn_eq_sum_updateFinset {M : Type*} [AddCommMonoid M]
    (w : Finset (GridNode × GridNode)) (F : GridEdgeTuple R ι → M) :
    ∑ S ∈ gridTuplesOn R ι w, F S =
      ∑ x : (∀ e : w, Matrix (ι e.val.2) (ι e.val.1) R), F (updateFinset 0 w x) := by
  rw [gridTuplesOn, sum_map]
  rfl

/-- On a disjoint union of edge sets, the matrices on the two parts can be summed independently. -/
lemma sum_gridTuplesOn_union {M : Type*} [AddCommMonoid M] {w w' : Finset (GridNode × GridNode)}
    (hw : Disjoint w w') (F : GridEdgeTuple R ι → M) :
    ∑ S ∈ gridTuplesOn R ι (w ∪ w'), F S =
      ∑ S ∈ gridTuplesOn R ι w, ∑ S' ∈ gridTuplesOn R ι w', F (w.piecewise S S') := by
  let e := Equiv.piFinsetUnion (fun i ↦ Matrix (ι i.2) (ι i.1) R) hw
  rw [sum_gridTuplesOn_eq_sum_updateFinset, ← e.sum_comp, Fintype.sum_prod_type,
    sum_gridTuplesOn_eq_sum_updateFinset]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_gridTuplesOn_eq_sum_updateFinset]
  refine sum_congr rfl fun y _ ↦ congrArg F ?_
  rw [← updateFinset_updateFinset hw]
  funext i
  by_cases hi : i ∈ w
  · simp [updateFinset, hi, disjoint_left.1 hw hi]
  · by_cases hi' : i ∈ w' <;> simp [updateFinset, hi, hi']

/-- Adding an edge `e ∉ edges` adds an independent sum over the matrix at `e`. -/
lemma sum_gridTuplesOn_insert {edges : Finset (GridNode × GridNode)} {e : GridNode × GridNode}
    {M : Type*} [AddCommMonoid M] (he : e ∉ edges) (F : GridEdgeTuple R ι → M) :
    ∑ S ∈ gridTuplesOn R ι (insert e edges), F S =
      ∑ S ∈ gridTuplesOn R ι edges,
        ∑ y : Matrix (ι e.2) (ι e.1) R,
          F (update S e y) := by
  rw [← union_singleton, sum_gridTuplesOn_union (disjoint_singleton_right.2 he)]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [sum_gridTuplesOn_eq_sum_updateFinset, ← (Equiv.piUnique _).symm.sum_comp]
  refine sum_congr rfl fun y _ ↦ congrArg F ?_
  rw [update_eq_updateFinset]
  funext i
  by_cases hi : i = e
  · subst i
    simp [updateFinset, he]
  · by_cases hw : i ∈ edges
    · simp [updateFinset, hi, hw]
    · simp [updateFinset, hi, hw, mem_gridTuplesOn.1 hS i hw]

/-- Adding two distinct edges off `edges` adds independent matrix sums in insertion order. -/
lemma sum_gridTuplesOn_insert₂ {edges : Finset (GridNode × GridNode)} {e₁ e₂ : GridNode × GridNode}
    {M : Type*} [AddCommMonoid M] (h₁ : e₁ ∉ edges) (h₂ : e₂ ∉ edges) (h_ne : e₂ ≠ e₁)
    (F : GridEdgeTuple R ι → M) :
    ∑ S ∈ gridTuplesOn R ι (insert e₂ (insert e₁ edges)), F S =
      ∑ S ∈ gridTuplesOn R ι edges,
        ∑ A : Matrix (ι e₁.2) (ι e₁.1) R,
          ∑ B : Matrix (ι e₂.2) (ι e₂.1) R,
            F (update (update S e₁ A) e₂ B) := by
  have h₂' : e₂ ∉ insert e₁ edges := by simp [h₂, h_ne]
  rw [sum_gridTuplesOn_insert h₂', sum_gridTuplesOn_insert h₁]

/-- For each edge, the number of coordinates is the product of the two node ranks. -/
lemma card_gridTuplesOn (w : Finset (GridNode × GridNode)) :
    #(gridTuplesOn R ι w) =
      Fintype.card R ^ (∑ e ∈ w, Fintype.card (ι e.1) * Fintype.card (ι e.2)) := by
  rw [gridTuplesOn, card_map, card_univ, Fintype.card_pi, ← prod_pow_eq_pow_sum,
    prod_coe_sort w (fun e ↦ Fintype.card (Matrix (ι e.2) (ι e.1) R))]
  exact prod_congr rfl fun e _ ↦ by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ← pow_mul]

/-- Uniform bounds on the ranks of both ends of every edge bound the tuple count. -/
lemma card_gridTuplesOn_le {w : Finset (GridNode × GridNode)} {r : ℕ}
    (h : ∀ e ∈ w, Fintype.card (ι e.1) ≤ r ∧ Fintype.card (ι e.2) ≤ r) :
    #(gridTuplesOn R ι w) ≤ (Fintype.card R ^ r ^ 2) ^ #w := by
  rw [card_gridTuplesOn, ← pow_mul]
  apply Nat.pow_le_pow_right Fintype.card_pos
  calc
    ∑ e ∈ w, Fintype.card (ι e.1) * Fintype.card (ι e.2) ≤ ∑ _e ∈ w, r ^ 2 :=
      sum_le_sum fun e he ↦ (by simpa [sq] using Nat.mul_le_mul (h e he).1 (h e he).2)
    _ = r ^ 2 * #w := by simp [Nat.mul_comm]

/-- A two-grid path of length `m` has at most `2 * m` edges. Apply the uniform
matrix bound using rank bounds only on nodes in its grid. -/
lemma card_gridTuplesOn_path_le {m r : ℕ} (Γ : ThetaLift.TwoGridPath m)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ r) :
    #(gridTuplesOn R ι Γ.edges) ≤ (Fintype.card R ^ r ^ 2) ^ (2 * m) := by
  have h_card : #Γ.edges ≤ 2 * m := by
    have h_half (z : Bool) :
        #((Γ.half z).edges z) + 0 + Γ.diagonalIndex ≤ Γ.diagonalIndex + m :=
      (Γ.half z).card_edges_le
    have h_union : #Γ.edges ≤ #((Γ.half false).edges false) + #((Γ.half true).edges true) :=
      card_union_le _ _
    grind [ThetaLift.TwoGridPath.diagonalIndex_le]
  have h_ends (e : GridNode × GridNode) (he : e ∈ Γ.edges) :
      Fintype.card (ι e.1) ≤ r ∧ Fintype.card (ι e.2) ≤ r := by
    obtain ⟨z, hz⟩ : ∃ z : Bool, e ∈ (Γ.half z).edges z := by
      simpa [ThetaLift.TwoGridPath.edges] using he
    obtain ⟨-, -, -, hp_le, hq_le⟩ := ThetaLift.GridPath.eq_and_le_of_mem_edges hz
    have hq : e.2.2 ≤ (m, m) := hq_le.trans ⟨Γ.diagonalIndex_le, le_rfl⟩
    exact ⟨h_rank e.1 (hp_le.trans hq), h_rank e.2 hq⟩
  exact (card_gridTuplesOn_le h_ends).trans
    (Nat.pow_le_pow_right (pow_pos Fintype.card_pos _) h_card)

end Supported

/-- The number of summands before counting the level classes, with `N` roots of unity allowed for
each tuple supported on the last path. -/
def lastPathPeriodTermCount (R : Type*) [Zero R] [Fintype R]
    (ι : GridNode → Type*) [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] (m N : ℕ) : ℕ :=
  N * (gridTuplesOn R ι (ThetaLift.TwoGridPath.last m).edges).card


section Action

variable {R : Type*} [CommRing R] [Fintype R] {ι : GridNode → Type*}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {w : Finset (GridNode × GridNode)}

/-- The right action of a node family permutes the tuples supported on the edges `w`. -/
def gridTupleActionEquiv (g : GridNodeFamily R ι) : (gridTuplesOn R ι w) ≃ (gridTuplesOn R ι w) :=
  let mapTuple (h : GridNodeFamily R ι) (S : gridTuplesOn R ι w) : gridTuplesOn R ι w :=
    ⟨gridTupleAction h S, mem_gridTuplesOn.2 fun e he ↦ by
      simp [gridTupleAction, mem_gridTuplesOn.1 S.property e he]⟩
  { toFun := mapTuple g
    invFun := mapTuple g⁻¹
    left_inv := fun S ↦ Subtype.ext (by
      simp [mapTuple, ← gridTupleAction_mul, gridTupleAction_one])
    right_inv := fun S ↦ Subtype.ext (by
      simp [mapTuple, ← gridTupleAction_mul, gridTupleAction_one]) }

lemma gridTupleActionEquiv_apply_val (g : GridNodeFamily R ι) (S : gridTuplesOn R ι w) :
    (gridTupleActionEquiv g S).val = gridTupleAction g S.val := rfl

/-- Summing over the tuples supported on `w` is invariant under the node-family permutation. -/
lemma sum_gridTuplesOn_gridTupleAction {M : Type*} [AddCommMonoid M] (g : GridNodeFamily R ι)
    (F : GridEdgeTuple R ι → M) :
    ∑ S ∈ gridTuplesOn R ι w, F (gridTupleAction g S) = ∑ S ∈ gridTuplesOn R ι w, F S := by
  calc
    _ = ∑ S : gridTuplesOn R ι w, F (gridTupleAction g S.val) :=
      (sum_coe_sort (gridTuplesOn R ι w) (fun S ↦ F (gridTupleAction g S))).symm
    _ = ∑ S : gridTuplesOn R ι w, F S.val := by
      simpa only [gridTupleActionEquiv_apply_val] using
        (gridTupleActionEquiv (w := w) g).sum_comp (fun S ↦ F S.val)
    _ = _ := sum_coe_sort (gridTuplesOn R ι w) F

end Action

end ThetaLift
