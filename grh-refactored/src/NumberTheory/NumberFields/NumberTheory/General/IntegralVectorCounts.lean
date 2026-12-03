module

public import Foundations.Analysis.General.Analysis.PackingAndSobolev
public import NumberTheory.NumberFields.ClassField.Places.SUnitsAndClassNumber

/-!
# Counting integral vectors with bounded conjugates

The complex embeddings separate integral vectors. A packing bound controls the number of vectors
with uniformly bounded entries.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

namespace NumberFields.Filling
end NumberFields.Filling

@[expose] public section

namespace NumberFields.Filling
open MatrixAlgebra.Filling

open NumberField Set ENNReal

/-- Few integral vectors have bounded conjugates. If `f` maps `A` injectively to vectors in `E^ι`
whose entries are algebraic integers of absolute value at most `r` under the embedding `Φ v` of
every infinite place `v` (chosen by the instance `PlaceEmbedding E`), then `A` has at most
`(1 + 2 r) ^ (2 |ι| m)` elements, where `m = Core.numInfPlaces E` is the number of infinite
places. -/
lemma encard_le_of_isIntegral_norm_le {α ι E : Type*} [Fintype ι] {A : Set α} [Field E]
    [NumberField E] [PlaceEmbedding E] {r : ℝ} (f : α → ι → E) (hr : 0 ≤ r)
    (hf : ∀ a ∈ A, ∀ i : ι, IsIntegral ℤ (f a i) ∧ ∀ v : InfinitePlace E, ‖Φ v (f a i)‖ ≤ r)
    (h_inj : InjOn f A) :
    A.encard ≤ ENNReal.ofReal ((1 + 2 * r) ^ (Fintype.card ι * Core.numInfPlaces E * 2)) := by
  -- Embed `A` in `ℂ ^ (ι × places)`, a real space of dimension `card ι * Core.numInfPlaces E * 2`.
  -- The image lies in the ball of radius `r` and its points are at distance at least `1`.
  let F (a : α) (p : ι × InfinitePlace E) : ℂ := Φ p.2 (f a p.1)
  have h_separated : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ ‖F a - F b‖ := by
    -- An algebraic integer whose conjugates all have absolute value below `1` is zero.
    intro a ha b hb hab
    by_contra! h_close
    have h_ne : f a ≠ f b := fun h_eq ↦ hab (h_inj ha hb h_eq)
    refine h_ne (funext fun i ↦ eq_of_sub_eq_zero ?_)
    have h_integral : IsIntegral ℤ (f a i - f b i) := (hf a ha i).left.sub (hf b hb i).left
    refine eq_zero_of_forall_norm_lt_one h_integral fun v ↦ ?_
    have h_lt : ‖(F a - F b) (i, v)‖ < 1 := (norm_le_pi_norm _ (i, v)).trans_lt h_close
    simpa [F] using h_lt
  have h_bounded : ∀ a ∈ A, ‖F a‖ ≤ r := fun a ha ↦
    (pi_norm_le_iff_of_nonneg hr).2 fun p ↦ (hf a ha p.1).right p.2
  -- The packing bound: `1`-separated points in a ball of radius `r` number at most
  -- `(1 + 2 r) ^ dim`.
  grw [encard_le_of_separated one_pos hr h_separated h_bounded]
  simp [Module.finrank_pi_fintype]

end NumberFields.Filling
