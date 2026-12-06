module

public import AutomorphicTheory.ThetaLift.Grid.PathData
public import AutomorphicTheory.ThetaLift.Grid.PointData

/-!
# Path data from first-column residue indicators

The weighted coset sum of the two initial column point data transforms by the edge
characters and is supported on split injections on the vertical edges.

## Relation to the literature
Source: known.
-/

open Finset Matrix MatrixAlgebra

@[expose] public section



namespace ThetaLift

variable {R : Type*} [CommRing R] {ι : GridNode → Type*}
  [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- Weighted translates of the first point datum form path data. Their root count is bounded by
the number of cosets, and local reduction of the reference inclusions controls their support. -/
lemma isGridPathDatum_firstPathDatum [Finite R] {A : Bool → Type*}
    [∀ z, CommRing (A z)] [∀ z, DecidableEq (A z)]
    (m : ℕ) (level : ∀ z : Bool, ∀ i : ℕ, Subgroup (GL (ι (z, 0, i)) R))
    [∀ p : Bool × Fin m, Fintype (GL (ι (p.1, 0, p.2)) R ⧸ level p.1 p.2)]
    (diagonal : ∀ a, GL (ι (false, a, a)) R →* GL (ι (true, a, a)) R)
    (χ : GridNode × GridNode → MulChar R ℂ)
    (ρ : ∀ z : Bool, R →+* A z) [IsLocalHom (ρ false)]
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (A z))
    (lift : ∀ i, Matrix (ι (false, 0, i + 1)) (ι (false, 0, i)) R)
    (h_lift : ∀ i < m, (lift i).map (ρ false) = reference false i ∧ HasLeftInv (lift i))
    (h_trivial : level false 0 = ⊥)
    (h_fixed : ∀ k : GridNodeFamily R ι, (∀ z : Bool, ∀ i ≤ m, k (z, 0, i) ∈ level z i) →
      ∀ S, gridEdgeCharProd χ k (TwoGridPath.first m).edges *
        firstPointDatum ρ m reference (gridTupleAction k S) = firstPointDatum ρ m reference S)
    {N : ℕ} (h_card : Fintype.card (FirstPathLevelCosets m level) ≤ N) :
    IsGridPathDatum (gridLevelAndDiagonalGroup m (fun z ↦ level z m) diagonal)
      χ N (TwoGridPath.first m).edges (firstPathDatum m level (diagonal 0) χ (firstPointDatum ρ m reference)) where
  dependsOn S S' hS := by
    have h_column (x : FirstPathLevelCosets m level) (z : Bool) :
        columnPointDatum (ρ z) z 0 0 m (reference z) (gridTupleAction (x.family (diagonal 0)) S) =
        columnPointDatum (ρ z) z 0 0 m (reference z) (gridTupleAction (x.family (diagonal 0)) S') :=
      columnPointDatum_congr fun i hi ↦ by
        simp only [gridTupleAction]
        rw [hS _ (TwoGridPath.mem_edges_first.2 ⟨z, i, (mem_Ico.1 hi).2, rfl⟩)]
    simp only [firstPathDatum, firstPointDatum, h_column]
  invariant g hg S := by
    obtain ⟨h_end, h_diag⟩ := mem_gridLevelAndDiagonalGroup.1 hg
    exact firstPathDatum_gridTupleAction m level (diagonal 0) χ (firstPointDatum ρ m reference)
      h_trivial h_fixed g h_end (h_diag 0) S
  hasLeftInv S hS e he h_vertical := by
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨z, i, hi, rfl⟩ := TwoGridPath.mem_edges_first.1 he
    obtain rfl : z = false := by simpa [IsGridVerticalEdge] using h_vertical
    let g := x.family (diagonal 0)
    have h_column : columnPointDatum (ρ false) false 0 0 m (reference false) (gridTupleAction g S) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul hx)
    have h_point := prod_ne_zero_iff.1 h_column i (mem_Ico.2 ⟨Nat.zero_le _, hi⟩)
    obtain ⟨h_map, h_inclusion⟩ := h_lift i hi
    rw [← h_map] at h_point
    obtain ⟨L, hL⟩ := hasLeftInv_of_reducedPointDatum_ne_zero (ρ false) h_inclusion h_point
    refine ⟨(g (false, 0, i)).val * L * (g (false, 0, i + 1))⁻¹.val, ?_⟩
    simpa [gridTupleAction, Matrix.mul_assoc] using congrArg
      (fun M ↦ (g (false, 0, i)).val * M * (g (false, 0, i))⁻¹.val) hL
  isSumOfRootsOfUnity S := by
    have h_point (U : GridEdgeTuple R ι) : IsSumOfRootsOfUnity 1 (firstPointDatum ρ m reference U) := by
      by_cases hU : firstPointDatum ρ m reference U = 0
      · simpa only [hU] using IsSumOfRootsOfUnity.zero
      unfold firstPointDatum at hU ⊢
      rw [columnPointDatum_eq_one_of_ne_zero (left_ne_zero_of_mul hU),
        columnPointDatum_eq_one_of_ne_zero (right_ne_zero_of_mul hU), mul_one]
      exact .of_isOfFinOrder .one
    have h_sum : IsSumOfRootsOfUnity (Fintype.card (FirstPathLevelCosets m level) * 1)
        (firstPathDatum m level (diagonal 0) χ (firstPointDatum ρ m reference) S) :=
      .sum fun x ↦ (h_point _).mul_left (isOfFinOrder_gridEdgeCharProd χ (x.family (diagonal 0)) _)
    exact h_sum.mono (by simpa using h_card)

end ThetaLift

end
