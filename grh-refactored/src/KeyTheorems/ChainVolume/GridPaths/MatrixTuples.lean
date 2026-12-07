module

public import AutomorphicTheory.ThetaLift.Grid.SupportedGridTuples

/-!
# Matrices on the edges of grid paths

A numbering of the supported edges identifies a grid tuple with the matrices on those edges.
For the first and last paths the numbering gives a column or row in either grid and a step in it.
-/

open Finset Matrix

@[expose] public section

namespace ThetaLift

variable {R : Type*} [Zero R] [Fintype R] {ι : GridNode → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]

/-- Read the matrices on supported edges in the given order. The inverse fills the other
edges with zero. -/
noncomputable def gridTuplesOnEquiv {I : Type*}
    (w : Finset (GridNode × GridNode)) (numbering : I ≃ ↥w) :
    ↥(gridTuplesOn R ι w) ≃ (∀ i, Matrix (ι (numbering i).val.2) (ι (numbering i).val.1) R) := by
  classical
  let restrict : ↥(gridTuplesOn R ι w) ≃ (∀ e : w, Matrix (ι e.val.2) (ι e.val.1) R) :=
    { toFun := fun S e ↦ S.val e.val
      invFun := fun matrices ↦ ⟨Function.updateFinset 0 w matrices,
        mem_gridTuplesOn.2 fun e he ↦ by simp [Function.updateFinset, he]⟩
      left_inv := fun S ↦ Subtype.ext (funext fun e ↦ by
        by_cases he : e ∈ w
        · simp [Function.updateFinset, he]
        · simp [Function.updateFinset, he, mem_gridTuplesOn.1 S.property e he])
      right_inv := fun matrices ↦ by
        funext e
        simp [Function.updateFinset, e.property] }
  exact restrict.trans (Equiv.piCongrLeft (fun e : w ↦ Matrix (ι e.val.2) (ι e.val.1) R)
    numbering).symm

/-- Read the matrices on the two columns of the first path in their step order. -/
noncomputable def firstPathMatricesEquiv (m : ℕ) :
    ↥(gridTuplesOn R ι (TwoGridPath.first m).edges) ≃
      (∀ z (i : ↥(Ico 0 m)), Matrix (ι (z, 0, i.val + 1)) (ι (z, 0, i.val)) R) := by
  let numbering : (Σ _ : Bool, ↥(Ico 0 m)) ≃ ↥(TwoGridPath.first m).edges :=
    Equiv.ofBijective (fun p ↦ ⟨columnEdge p.1 0 p.2.val,
      TwoGridPath.mem_edges_first.mpr ⟨p.1, p.2.val, (mem_Ico.mp p.2.property).2, rfl⟩⟩) <| by
      constructor
      · rintro ⟨z, i⟩ ⟨z', j⟩ h
        have hz : z = z' := congrArg (fun e : ↥(TwoGridPath.first m).edges ↦ e.val.1.1) h
        subst z'
        have hi : i = j := Subtype.ext (congrArg
          (fun e : ↥(TwoGridPath.first m).edges ↦ e.val.1.2.2) h)
        subst j
        rfl
      · rintro ⟨e, he⟩
        obtain ⟨z, i, hi, rfl⟩ := TwoGridPath.mem_edges_first.mp he
        exact ⟨⟨z, ⟨i, mem_Ico.mpr ⟨Nat.zero_le i, hi⟩⟩⟩, rfl⟩
  exact (gridTuplesOnEquiv (R := R) (ι := ι) _ numbering).trans
    (Equiv.piCurry fun z (i : ↥(Ico 0 m)) ↦ Matrix (ι (z, 0, i.val + 1)) (ι (z, 0, i.val)) R)

@[simp]
lemma firstPathMatricesEquiv_apply (m : ℕ)
    (S : ↥(gridTuplesOn R ι (TwoGridPath.first m).edges)) (z : Bool) (i : ↥(Ico 0 m)) :
    firstPathMatricesEquiv m S z i = S.val (columnEdge z 0 i.val) := rfl

/-- Read the matrices on the two rows of the last path in their step order. -/
noncomputable def lastPathMatricesEquiv (m : ℕ) :
    ↥(gridTuplesOn R ι (TwoGridPath.last m).edges) ≃
      (∀ z (i : ↥(Ico 0 m)), Matrix (ι (z, i.val + 1, m)) (ι (z, i.val, m)) R) := by
  let numbering : (Σ _ : Bool, ↥(Ico 0 m)) ≃ ↥(TwoGridPath.last m).edges :=
    Equiv.ofBijective (fun p ↦ ⟨rowEdge p.1 p.2.val m, by
      rcases p with ⟨z, i⟩
      rw [TwoGridPath.edges_last]
      cases z
      · exact mem_union_left _ (mem_image.mpr ⟨i.val, mem_range.mpr (mem_Ico.mp i.property).2, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨i.val, mem_range.mpr (mem_Ico.mp i.property).2, rfl⟩)⟩) <| by
      constructor
      · rintro ⟨z, i⟩ ⟨z', j⟩ h
        have hz : z = z' := congrArg (fun e : ↥(TwoGridPath.last m).edges ↦ e.val.1.1) h
        subst z'
        have hi : i = j := Subtype.ext (congrArg (fun e : ↥(TwoGridPath.last m).edges ↦ e.val.1.2.1) h)
        subst j
        rfl
      · rintro ⟨e, he⟩
        rw [TwoGridPath.edges_last] at he
        rcases mem_union.mp he with he | he
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
          exact ⟨⟨false, ⟨i, mem_Ico.mpr ⟨Nat.zero_le i, mem_range.mp hi⟩⟩⟩, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
          exact ⟨⟨true, ⟨i, mem_Ico.mpr ⟨Nat.zero_le i, mem_range.mp hi⟩⟩⟩, rfl⟩
  exact (gridTuplesOnEquiv (R := R) (ι := ι) _ numbering).trans
    (Equiv.piCurry fun z (i : ↥(Ico 0 m)) ↦ Matrix (ι (z, i.val + 1, m)) (ι (z, i.val, m)) R)

@[simp]
lemma lastPathMatricesEquiv_apply (m : ℕ)
    (S : ↥(gridTuplesOn R ι (TwoGridPath.last m).edges)) (z : Bool) (i : ↥(Ico 0 m)) :
    lastPathMatricesEquiv m S z i = S.val (rowEdge z i.val m) := rfl

end ThetaLift
