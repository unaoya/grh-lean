module

public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import Mathlib.Data.Fintype.Card

/-!
# Determinant weights along a theta-lift path

At the source of a lift, each column of the diagram of height equal to the source rank
contributes to the determinant exponent of the weight.

## Relation to the literature
Source: known.
-/

open DiscreteSeries NumberField

@[expose] public section


open Exchange

namespace ThetaLift

/-- The source determinant exponent given by the upper character weight and the columns at the
source rank. -/
def liftSourceDetExp {Φ : Type} (n : Type) [Fintype n] (κ : Φ → ℕ → ℕ)
    (upperWeight : Φ → ℤ) (τ : Φ) : ℤ :=
  upperWeight τ + κ τ (Fintype.card n)

/-- For increasing ranks, assigning the same multiplicity to each new rank and zero to
intermediate heights gives lift weights at every step. The initial parameter therefore
propagates along every definite correspondence in the path. -/
lemma pathWeights_of_columnMultiplicities
    {E : Type} [Field E] [NumberField E] {ι : ℕ → Type} [∀ j, Fintype (ι j)]
    (κ : InfinitePlace E → ℕ → ℕ) (lowerWeight upperWeight : ℕ → InfinitePlace E → ℤ)
    (l : ∀ j, InfinitePlace E → ι j → ℤ) {m d : ℕ}
    (h_rank : StrictMono fun j ↦ Fintype.card (ι j))
    (h_above : ∀ w k, Fintype.card (ι 0) < k →
      κ w k = (Set.range fun j ↦ Fintype.card (ι j)).indicator (fun _ ↦ d) k)
    (h_weight : ∀ j w, lowerWeight j w = upperWeight (j + 1) w + d)
    (h_first : IsHCParam κ (liftSourceDetExp (ι 0) κ (upperWeight 0)) (l 0))
    (h_edge : ∀ j, j + 1 ≤ m →
      ParamsCorrespond (lowerWeight j) (upperWeight j) (l j) (l (j + 1)) 1 1) :
    (∀ j, IsLiftWeight (ι j) (ι (j + 1)) κ (upperWeight j) (liftSourceDetExp (ι j) κ (upperWeight j))) ∧
    (∀ j, lowerWeight j = liftSourceDetExp (ι (j + 1)) κ (upperWeight (j + 1))) ∧
    ∀ j ≤ m, IsHCParam κ (liftSourceDetExp (ι j) κ (upperWeight j)) (l j) := by
  have h_lift (j : ℕ) :
      IsLiftWeight (ι j) (ι (j + 1)) κ (upperWeight j) (liftSourceDetExp (ι j) κ (upperWeight j)) := by
    refine ⟨fun w ↦ ⟨(h_rank j.lt_add_one).le, fun k hk ↦ ?_⟩, h_rank j.lt_add_one, rfl⟩
    obtain ⟨h_lower, h_upper⟩ := Finset.mem_Ioo.1 hk
    have h_not_rank (i : ℕ) : Fintype.card (ι i) ≠ k :=
      h_rank.monotone.ne_of_lt_of_lt_nat j h_lower h_upper i
    simp [h_above w k ((h_rank.monotone j.zero_le).trans_lt h_lower), h_not_rank]
  have h_next (j : ℕ) : lowerWeight j = liftSourceDetExp (ι (j + 1)) κ (upperWeight (j + 1)) := by
    ext w
    have h_columns : κ w (Fintype.card (ι (j + 1))) = d := by
      simp [h_above w _ (h_rank j.succ_pos)]
    simpa only [liftSourceDetExp, h_columns] using h_weight j w
  refine ⟨h_lift, h_next, fun j hj ↦ ?_⟩
  induction j with
  | zero => exact h_first
  | succ j ih =>
    rw [← h_next j]
    exact ((ih (by lia)).paramsCorrespond_iff (h_lift j)).1 (h_edge j hj)

end ThetaLift

end
