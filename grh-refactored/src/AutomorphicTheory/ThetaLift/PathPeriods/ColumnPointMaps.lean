module

public import AutomorphicTheory.ThetaLift.PathPeriods.GridFormMaps
public import AutomorphicTheory.ThetaLift.Grid.PointData
public import AutomorphicTheory.ThetaLift.Grid.SupportedGridTuples
public import Representations.DiscreteSeries.YoungDiagram.General.GridIndices

/-!
# Maps weighted by residue indicators along a column

Adding a column edge composes with its matrix-weighted map and sums over that edge.

## Relation to the literature
Source: known.
-/

open DiscreteSeries Finset Matrix NumberFields UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift

section PointDatum

variable {R R' : Type*} [CommRing R] [CommRing R'] [DecidableEq R']
  {ι : GridNode → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]

/-- After putting a matrix on the first edge of a column, its residue indicator factors out
of the point datum of the whole column. -/
lemma columnPointDatum_update {ρ : R →+* R'} {z : Bool} {a b m : ℕ}
    (reference : ∀ i, Matrix (ι (z, a, i + 1)) (ι (z, a, i)) R')
    (hb : b < m) (S : GridEdgeTuple R ι) (y : Matrix (ι (z, a, b + 1)) (ι (z, a, b)) R) :
    columnPointDatum ρ z a b m reference (Function.update S (columnEdge z a b) y) =
      reducedPointDatum ρ (reference b) y * columnPointDatum ρ z a (b + 1) m reference S := by
  rw [columnPointDatum, prod_eq_prod_Ico_succ_bot hb, Function.update_self]
  refine congrArg _ (columnPointDatum_congr fun i hi ↦ ?_)
  apply Function.update_of_ne
  exact fun h ↦ (ne_of_gt (Nat.lt_of_succ_le (mem_Ico.1 hi).1)) (congrArg (fun e : GridNode × GridNode ↦ e.1.2.2) h)

end PointDatum

/-- Compose the sum over the matrix on the first edge with the weighted sum over the other edges.
The result is the sum over the bigger support, with the point datum for the extended column. -/
lemma sum_columnPointDatum_comp
    {R R' V W X : Type*} [CommRing R] [Fintype R] [CommRing R'] [DecidableEq R']
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W] [AddCommMonoid X] [Module ℂ X]
    {ι : GridNode → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (ρ : R →+* R') {z : Bool} {a b m : ℕ}
    (reference : ∀ i, Matrix (ι (z, a, i + 1)) (ι (z, a, i)) R')
    (hb : b < m) {edges : Finset (GridNode × GridNode)} (h_new : columnEdge z a b ∉ edges)
    (step : Matrix (ι (z, a, b + 1)) (ι (z, a, b)) R → W →ₗ[ℂ] X)
    (tail : GridEdgeTuple R ι → V →ₗ[ℂ] W)
    (h_tail : ∀ S y, tail (Function.update S (columnEdge z a b) y) = tail S) :
    (∑ y, reducedPointDatum ρ (reference b) y • step y).comp
        (∑ S ∈ gridTuplesOn R ι edges, columnPointDatum ρ z a (b + 1) m reference S • tail S) =
      ∑ S ∈ gridTuplesOn R ι (insert (columnEdge z a b) edges),
        columnPointDatum ρ z a b m reference S • (step (S (columnEdge z a b))).comp (tail S) := by
  rw [sum_gridTuplesOn_insert h_new]
  ext v : 1
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    columnPointDatum_update reference hb, Function.update_self, h_tail, smul_sum, smul_smul]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [mul_comm (columnPointDatum ρ z a (b + 1) m reference S) (reducedPointDatum ρ (reference b) y)]

section ColumnFormMaps

variable {I E R R' : Type} [Fintype I] [DecidableEq I] [Field E] [CMType E]
  [CommRing R] [Fintype R] [CommRing R'] [Fintype R'] [DecidableEq R']
  {t m b : ℕ} {z : Bool}

local notation "Node" => (fun p : GridNode ↦
  GridNodeIndex I t (Prod.fst p) (Prod.fst (Prod.snd p)) (Prod.snd (Prod.snd p)))

local instance : ∀ p : GridNode, Fintype (Node p) := fun _ ↦ inferInstance
local instance : ∀ p : GridNode, DecidableEq (Node p) := fun _ ↦ inferInstance
local instance : ∀ a j, Fintype (Node (z, a, j)) := fun _ _ ↦ inferInstance
local instance : ∀ a j, DecidableEq (Node (z, a, j)) := fun _ _ ↦ inferInstance

/-- The composite of the reduced point lifts down the first column is the product of the
general linear group orders times the sum of the matrix-weighted path maps. -/
lemma gridPathFormMap_column_eq_sum
    {sign : ∀ (a j : ℕ), Node (z, a, j) → ℤˣ}
    (ρ : R →+* R') (reference : ∀ j, Matrix (Node (z, 0, j + 1)) (Node (z, 0, j)) R')
    (V : ∀ a j, Space E (Node (z, a, j)) (sign a j))
    (κ : ∀ a j, GInf E (sign a j) → ℂ)
    (down : ∀ a j, Matrix (Node (z, a, j + 1)) (Node (z, a, j)) R →
      (V a (j + 1)).Form (κ a (j + 1)) →ₗ[ℂ] (V a j).Form (κ a j))
    (right : GridEdgeTuple R Node → ∀ a j,
      (V a j).Form (κ a j) →ₗ[ℂ] (V (a + 1) j).Form (κ (a + 1) j))
    (hb : b ≤ m) :
    Nat.decreasingInduction (motive := fun j _ ↦ (V 0 m).Form (κ 0 m) →ₗ[ℂ] (V 0 j).Form (κ 0 j))
      (fun j _ L ↦ ((Fintype.card (GL (Node (z, 0, j)) R') : ℂ) •
        ∑ y, reducedPointDatum ρ (reference j) y • down 0 j y).comp L)
      LinearMap.id hb =
      (∏ j ∈ Ico b m, (Fintype.card (GL (Node (z, 0, j)) R') : ℂ)) •
        ∑ S ∈ gridTuplesOn R Node ((GridPath.column hb).edges z),
          columnPointDatum ρ z 0 b m reference S •
            gridPathFormMap V κ (fun a j ↦ down a j (S (columnEdge z a j))) (right S) (GridPath.column hb) := by
  induction hb using Nat.decreasingInduction with
  | self =>
    simp [Nat.decreasingInduction_self, GridPath.column_self, GridPath.edges, gridPathFormMap,
      gridTuplesOn_empty, columnPointDatum]
  | of_succ b hb ih =>
    have h_new : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by
      simp [GridPath.edges_column]
    let tail (S : GridEdgeTuple R Node) :=
      gridPathFormMap V κ (fun a j ↦ down a j (S (columnEdge z a j))) (right S) (GridPath.column hb)
    have h_tail (S : GridEdgeTuple R Node)
        (y : Matrix (Node (z, 0, b + 1)) (Node (z, 0, b)) R) :
        tail (Function.update S (columnEdge z 0 b) y) = tail S := by
      refine gridPathFormMap_congr (z := z) V κ
        (fun a j ↦ down a j (Function.update S (columnEdge z 0 b) y (columnEdge z a j)))
        (right (Function.update S (columnEdge z 0 b) y))
        (downMap' := fun a j ↦ down a j (S (columnEdge z a j))) (rightMap' := right S)
        (GridPath.column hb) ?_ ?_
      · intro i j he
        have h_ne : columnEdge z i j ≠ columnEdge z 0 b := fun h ↦ h_new (h ▸ he)
        rw [Function.update_of_ne h_ne]
      · intro i j he
        rw [GridPath.edges_column] at he
        obtain ⟨k, _, hk⟩ := mem_image.mp he
        have h_impossible : 0 = i + 1 := congrArg (fun e : GridNode × GridNode ↦ e.2.2.1) hk
        omega
    rw [Nat.decreasingInduction_succ_left (smn := hb), ih, LinearMap.smul_comp, LinearMap.comp_smul,
      prod_eq_prod_Ico_succ_bot hb, smul_smul]
    congr 1
    simpa only [tail, GridPath.column_of_lt hb, GridPath.edges, gridPathFormMap] using
      sum_columnPointDatum_comp ρ reference hb h_new (down 0 b) tail h_tail

end ColumnFormMaps

end ThetaLift

end
