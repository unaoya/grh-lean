module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Bounded sums of roots of unity

The predicate `IsSumOfRootsOfUnity N z` bounds the size of a multiset of roots of unity
summing to `z`. Multiplication by a root preserves the bound. A finite sum over `X`
multiplies the bound by `card X`. If `A` contains `0` and all products `c * a` with `c`
a root of unity, the same multiset calculation gives `z * a ∈ N • A`.

## Relation to the literature

Source: undetermined.
-/

open Finset Fintype

@[expose] public section

noncomputable section

namespace ThetaLift

/-- `z` is a sum of at most `N` roots of unity. -/
def IsSumOfRootsOfUnity (N : ℕ) (z : ℂ) : Prop :=
  ∃ s : Multiset ℂ, s.card ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = z

namespace IsSumOfRootsOfUnity

variable {N N' : ℕ} {z u : ℂ}

/-- The empty sum witnesses `IsSumOfRootsOfUnity N 0`. -/
lemma zero : IsSumOfRootsOfUnity N 0 := ⟨0, by simp, by simp, rfl⟩

/-- A root of unity `u` is a sum with bound `1`. -/
lemma of_isOfFinOrder (hu : IsOfFinOrder u) : IsSumOfRootsOfUnity 1 u :=
  ⟨{u}, by simp, by simpa using hu, by simp⟩

/-- A bound `N` can be replaced by a larger bound `N'`. -/
lemma mono (hz : IsSumOfRootsOfUnity N z) (hN : N ≤ N') : IsSumOfRootsOfUnity N' z :=
  hz.imp fun _ hs ↦ ⟨hs.1.trans hN, hs.2⟩

/-- Multiplying by a root of unity `u` preserves the bound `N`. -/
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

end ThetaLift

end
