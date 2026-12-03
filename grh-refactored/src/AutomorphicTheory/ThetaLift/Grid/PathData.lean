module

public import AutomorphicTheory.ThetaLift.Grid.SupportedGridTuples
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Data on the edges of a theta-lift path

The level subgroups at the initial nodes and the diagonal embeddings specify a subgroup of
node families. A path datum transforms under this subgroup by the determinant characters of the
edges. Its values are bounded sums of roots of unity.

## Relation to the literature
Source: known.
-/

open Fintype Finset Function Matrix MatrixAlgebra New.Data

@[expose] public section

namespace ThetaLift

/-- `z` is a sum of at most `N` roots of unity. -/
def IsSumOfRootsOfUnity (N : ℕ) (z : ℂ) : Prop :=
  ∃ s : Multiset ℂ, s.card ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = z

namespace IsSumOfRootsOfUnity

variable {N N' : ℕ} {z u : ℂ}

lemma zero : IsSumOfRootsOfUnity N 0 := ⟨0, by simp, by simp, rfl⟩

lemma of_isOfFinOrder (hu : IsOfFinOrder u) : IsSumOfRootsOfUnity 1 u :=
  ⟨{u}, by simp, by simpa using hu, by simp⟩

lemma mono (hz : IsSumOfRootsOfUnity N z) (hN : N ≤ N') : IsSumOfRootsOfUnity N' z :=
  hz.imp fun _ hs ↦ ⟨hs.1.trans hN, hs.2⟩

lemma mul_left (hz : IsSumOfRootsOfUnity N z) (hu : IsOfFinOrder u) :
    IsSumOfRootsOfUnity N (u * z) := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  refine ⟨s.map (u * ·), by simpa using h_card, ?_, by
    rw [Multiset.sum_map_mul_left, Multiset.map_id']⟩
  simpa using fun d hd ↦ hu.mul (h_root d hd)

/-- A sum over a finite type `X` of numbers that are sums of at most `N` roots of unity is a sum of
at most `card X * N` roots of unity. -/
lemma sum {X : Type*} [Fintype X] {f : X → ℂ} (hf : ∀ x : X, IsSumOfRootsOfUnity N (f x)) :
    IsSumOfRootsOfUnity (card X * N) (∑ x : X, f x) := by
  have h_exists : ∀ x : X,
      ∃ s : Multiset ℂ, s.card ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = f x := hf
  choose s h_card h_root h_sum using h_exists
  refine ⟨∑ x : X, s x, ?_, fun c hc ↦ ?_, by simp [Multiset.sum_sum, h_sum]⟩
  · simpa [Multiset.card_sum] using sum_le_card_nsmul univ _ N fun x _ ↦ h_card x
  · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hc
    exact h_root x c hx

open Pointwise in
/-- Let `z` be a sum of at most `N` roots of unity. If a set contains `0` and all multiples of `a`
by roots of unity, then `z * a` is a sum of `N` of its elements. -/
lemma mul_mem_nsmul (hz : IsSumOfRootsOfUnity N z) {a : ℂ} {A : Set ℂ} (h_zero : 0 ∈ A)
    (ha : ∀ c : ℂ, IsOfFinOrder c → c * a ∈ A) : z * a ∈ N • A := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  have h_mem (t : Multiset ℂ) (ht : ∀ c ∈ t, IsOfFinOrder c) : t.sum * a ∈ t.card • A := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons c t ih =>
      obtain ⟨hc, ht'⟩ := Multiset.forall_mem_cons.1 ht
      rw [Multiset.sum_cons, add_mul, Multiset.card_cons, succ_nsmul']
      exact Set.add_mem_add (ha c hc) (ih ht')
  exact Set.nsmul_subset_nsmul_right h_zero h_card (h_mem s h_root)

end IsSumOfRootsOfUnity

section ResidueLevel

variable {R A : Type*} [CommRing R] [CommRing A] {ι : GridNode → Type*}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- The residue level at a node is trivial on the first column of the lower grid and the kernel
of reduction at the other nodes. -/
def gridNodeResidueLevel (reduce : R →+* A) (p : GridNode) : Subgroup (GL (ι p) R) :=
  if !p.1 ∧ p.2.1 = 0 then
    ⊥
  else
    (GeneralLinearGroup.map (n := ι p) reduce).ker

/-- The level at any node reduces to the identity. -/
lemma gridNodeResidueLevel_le_ker (reduce : R →+* A) (p : GridNode) :
    gridNodeResidueLevel (ι := ι) reduce p ≤ (GeneralLinearGroup.map (n := ι p) reduce).ker := by
  unfold gridNodeResidueLevel
  split <;> simp

end ResidueLevel

variable {R : Type*} [CommRing R] {ι : GridNode → Type*}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]

/-- The subgroup of node families that preserve the levels at the two initial nodes and
satisfy the prescribed diagonal embeddings. -/
def gridLevelAndDiagonalGroup (m : ℕ)
    (level : ∀ z : Bool, Subgroup (GL (ι (z, 0, m)) R))
    (diagonal : ∀ a : ℕ, GL (ι (false, a, a)) R →* GL (ι (true, a, a)) R) :
    Subgroup (GridNodeFamily R ι) where
  carrier := {g | (∀ z : Bool, g (z, 0, m) ∈ level z) ∧
    ∀ a : ℕ, g (true, a, a) = diagonal a (g (false, a, a))}
  one_mem' := ⟨fun z ↦ (level z).one_mem, by simp⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨fun z ↦ (level z).mul_mem (hg.1 z) (hh.1 z), fun a ↦ by
      simp only [Pi.mul_apply, hg.2 a, hh.2 a, map_mul]⟩
  inv_mem' := by
    intro g hg
    exact ⟨fun z ↦ (level z).inv_mem (hg.1 z), fun a ↦ by
      simp only [Pi.inv_apply, hg.2 a, map_inv]⟩

/-- Membership gives the two initial level conditions and the diagonal compatibility equations. -/
@[simp] lemma mem_gridLevelAndDiagonalGroup {m : ℕ}
    {level : ∀ z : Bool, Subgroup (GL (ι (z, 0, m)) R)}
    {diagonal : ∀ a : ℕ, GL (ι (false, a, a)) R →* GL (ι (true, a, a)) R}
    {g : GridNodeFamily R ι} :
    g ∈ gridLevelAndDiagonalGroup m level diagonal ↔
      (∀ z : Bool, g (z, 0, m) ∈ level z) ∧
        ∀ a : ℕ, g (true, a, a) = diagonal a (g (false, a, a)) := Iff.rfl

/-- A vertical edge raises the first coordinate in the upper grid or keeps it fixed in the lower grid. -/
abbrev IsGridVerticalEdge (p q : GridNode) : Prop := p.1 ↔ p.2.1 ≠ q.2.1

/-- Path data are functions of the matrices of the selected edges that transform by the edge
characters. They are supported on split injections on the vertical edges and have values that
are sums of at most the specified number of roots of unity. -/
structure IsGridPathDatum (G : Subgroup (GridNodeFamily R ι))
    (χ : GridNode × GridNode → MulChar R ℂ)
    (N : ℕ) (w : Finset (GridNode × GridNode)) (Ψ : GridEdgeTuple R ι → ℂ) : Prop where
  dependsOn : DependsOn Ψ w
  invariant (g : GridNodeFamily R ι) (hg : g ∈ G) (S : GridEdgeTuple R ι) :
    gridEdgeCharProd χ g w * Ψ (gridTupleAction g S) = Ψ S
  hasLeftInv (S : GridEdgeTuple R ι) (hS : Ψ S ≠ 0) :
    ∀ e ∈ w, IsGridVerticalEdge e.1 e.2 → HasLeftInv (S e)
  isSumOfRootsOfUnity (S : GridEdgeTuple R ι) : IsSumOfRootsOfUnity N (Ψ S)

namespace IsGridPathDatum

variable {G : Subgroup (GridNodeFamily R ι)} {χ : GridNode × GridNode → MulChar R ℂ}
    {N : ℕ} {w : Finset (GridNode × GridNode)} {Ψ : GridEdgeTuple R ι → ℂ}

lemma mono {N' : ℕ} (hΨ : IsGridPathDatum G χ N w Ψ) (hN : N ≤ N') :
    IsGridPathDatum G χ N' w Ψ :=
  { hΨ with isSumOfRootsOfUnity S := (hΨ.isSumOfRootsOfUnity S).mono hN }

/-- Translating the test function multiplies the sum by the product of edge characters. -/
lemma sum_gridTupleAction [Fintype R] (hΨ : IsGridPathDatum G χ N w Ψ)
    {g : GridNodeFamily R ι} (hg : g ∈ G) (f : GridEdgeTuple R ι → ℂ) :
    ∑ S ∈ gridTuplesOn R ι w, Ψ S * f (gridTupleAction g S) =
      gridEdgeCharProd χ g w * ∑ S ∈ gridTuplesOn R ι w, Ψ S * f S := by
  simp_rw [← sum_gridTuplesOn_gridTupleAction g fun S ↦ Ψ S * f S, mul_sum, ← mul_assoc,
    hΨ.invariant g hg]

end IsGridPathDatum

end ThetaLift
