module

public import AutomorphicTheory.ThetaLift.Grid.PointData
public import AutomorphicTheory.ThetaLift.Grid.SupportedGridTuples
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Pairing the columns of the first grid path

The columns have disjoint edges. A bilinear pairing of two column sums therefore uses
the first path point datum, which is the product of the two column point data.

## Relation to the literature
Source: known.
-/

open Finset Matrix

@[expose] public section



namespace ThetaLift

variable {R : Type*} [CommRing R] [Fintype R]
  {ι : GridNode → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {A : Bool → Type*} [∀ z, CommRing (A z)] [∀ z, DecidableEq (A z)]
  {U₀ U₁ V₀ V₁ : Type*} [AddCommMonoid U₀] [AddCommMonoid U₁]
  [AddCommMonoid V₀] [AddCommMonoid V₁]
  [Module ℂ U₀] [Module ℂ U₁] [Module ℂ V₀] [Module ℂ V₁]

/-- The weighted sum of the pairings along the first path is the pairing of the two weighted
column sums. This is the finite sum in the former `AdmissibleData.pairing_transposedChain_eq_sum`. -/
lemma sum_firstPointDatum_pairing
    (ρ : ∀ z : Bool, R →+* A z) (m : ℕ)
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (A z))
    (B : U₀ →ₗ[ℂ] U₁ →ₗ[ℂ] ℂ)
    (f₀ : GridEdgeTuple R ι → V₀ →ₗ[ℂ] U₀)
    (f₁ : GridEdgeTuple R ι → V₁ →ₗ[ℂ] U₁)
    (h₀ : ∀ {S T}, (∀ e ∈ (GridPath.column (Nat.zero_le m)).edges false, S e = T e) → f₀ S = f₀ T)
    (h₁ : ∀ {S T}, (∀ e ∈ (GridPath.column (Nat.zero_le m)).edges true, S e = T e) → f₁ S = f₁ T)
    (x₀ : V₀) (x₁ : V₁) :
    ∑ S ∈ gridTuplesOn R ι (TwoGridPath.first m).edges,
      firstPointDatum ρ m reference S * B (f₀ S x₀) (f₁ S x₁) =
      B ((∑ S ∈ gridTuplesOn R ι ((GridPath.column (Nat.zero_le m)).edges false),
        columnPointDatum (ρ false) false 0 0 m (reference false) S • f₀ S) x₀)
        ((∑ S ∈ gridTuplesOn R ι ((GridPath.column (Nat.zero_le m)).edges true),
          columnPointDatum (ρ true) true 0 0 m (reference true) S • f₁ S) x₁) := by
  let p : GridPath 0 m 0 0 := .column (Nat.zero_le m)
  have h_disjoint : Disjoint (p.edges false) (p.edges true) := p.disjoint_edges_of_ne p Bool.false_ne_true
  have h_left (S T : GridEdgeTuple R ι) :
      ∀ e ∈ p.edges false, (p.edges false).piecewise S T e = S e :=
    fun e he ↦ piecewise_eq_of_mem _ _ _ he
  have h_right (S T : GridEdgeTuple R ι) :
      ∀ e ∈ p.edges true, (p.edges false).piecewise S T e = T e :=
    fun e he ↦ piecewise_eq_of_notMem _ _ _ (disjoint_right.1 h_disjoint he)
  have h_mem (z : Bool) (i : ℕ) (hi : i ∈ Ico 0 m) : columnEdge z 0 i ∈ p.edges z := by
    change columnEdge z 0 i ∈ (GridPath.column (Nat.zero_le m)).edges z
    rw [GridPath.edges_column]
    exact mem_image_of_mem _ hi
  have h_datum (S T : GridEdgeTuple R ι) :
      firstPointDatum ρ m reference ((p.edges false).piecewise S T) =
        columnPointDatum (ρ false) false 0 0 m (reference false) S *
          columnPointDatum (ρ true) true 0 0 m (reference true) T := by
    rw [firstPointDatum]
    congr 1
    · exact columnPointDatum_congr fun i hi ↦ h_left S T _ (h_mem false i hi)
    · exact columnPointDatum_congr fun i hi ↦ h_right S T _ (h_mem true i hi)
  rw [show (TwoGridPath.first m).edges = p.edges false ∪ p.edges true from rfl,
    sum_gridTuplesOn_union h_disjoint, sum_comm]
  simp only [h_datum, h₀ (h_left _ _), h₁ (h_right _ _), map_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  ac_rfl

end ThetaLift

end
