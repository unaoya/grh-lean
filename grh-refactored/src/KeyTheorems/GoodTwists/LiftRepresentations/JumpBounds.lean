module

public import KeyTheorems.GoodTwists.LiftRepresentations.MainSummandWeights

/-!
# Hodge–Tate weights for a piecewise Harish–Chandra parameter

## Relation to the literature

Source: new. The Hodge–Tate jumps from a piecewise Harish-Chandra parameter satisfy the main summand
hypotheses of this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open NumberField Multiset

variable {E : Type*} [Field E] [PlaceEmbedding E]

/-- A diagram entry in the first segment contributes a jump within `t` of the signed lift weight. -/
lemma abs_descentPair_weight_add_liftWeight_le {k t w q : ℕ} {σ : E →+* ℂ} {u : ℤ}
    (hkt : k ≤ t) (hq : q + 1 < k)
    (hu : u = t / 2 - cmSign σ * ((k / 2 - 1 - q : ℤ) + w)) :
    |cmSign σ * u + w| ≤ t := by
  have hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
  grind

/-- If two values attached to each entry have nonnegative sum, at most one per entry is negative. -/
private lemma countP_neg_map_add_le_card {α : Type*} (s : Multiset α) (f g : α → ℤ)
    (h_sum : ∀ a ∈ s, 0 ≤ f a + g a) :
    (s.map f).countP (· < 0) + (s.map g).countP (· < 0) ≤ s.card := by
  have h_disjoint : s.filter (fun a ↦ f a < 0 ∧ g a < 0) = 0 :=
    filter_eq_nil.2 fun a ha ⟨hf, hg⟩ ↦ by
      have h := h_sum a ha
      omega
  rw [countP_map, countP_map, ← card_add, filter_add_filter, h_disjoint, add_zero]
  exact card_le_card (filter_le (fun a ↦ f a < 0 ∨ g a < 0) s)

variable {r k t m h : ℕ} {weight : ℕ → InfinitePlace E → ℕ}
  {parameter : InfinitePlace E → ℕ → ℤ}

/-- In the second segment the two lift weights have an integral number of gaps between them,
and the offset `h` is half a gap. This gives the lower and upper jump bounds. -/
lemma le_natAbs_descentPair_jump_and_le
    (hRank : r + 1 = k + m) (hGap : k + t + 1 ≤ h)
    (hStep : ∀ j v, weight j v = weight 0 v + j * (2 * h))
    {j : ℕ} (hj : j ∈ Set.Icc 1 m) (σ : E →+* ℂ) {q : ℕ}
    (hq_ge : k ≤ q + 1) (hq_lt : q < r) {u : ℤ}
    (hu : u = t / 2 - cmSign σ *
      ((h : ℤ) - weight (q + 2 - k) (InfinitePlace.mk σ) + weight j (InfinitePlace.mk σ))) :
    2 * h ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * m * (2 * h) := by
  let i := q + 2 - k
  have hi : q + 2 - k = i := rfl
  obtain ⟨hj_pos, hj_le⟩ := hj
  have hi_bound : 2 * h ≤ i * (2 * h) ∧ i * (2 * h) ≤ m * (2 * h) :=
    ⟨Nat.le_mul_of_pos_left _ (by dsimp [i]; omega), Nat.mul_le_mul_right _ (by dsimp [i]; omega)⟩
  have hj_bound : 2 * h ≤ j * (2 * h) ∧ j * (2 * h) ≤ m * (2 * h) :=
    ⟨Nat.le_mul_of_pos_left _ hj_pos, Nat.mul_le_mul_right _ hj_le⟩
  have h_apart : i * (2 * h) ≤ j * (2 * h) ∨ (j + 1) * (2 * h) ≤ i * (2 * h) :=
    (le_or_gt i j).imp (Nat.mul_le_mul_right _) (Nat.mul_le_mul_right _)
  rw [hi, hStep i, hStep j] at hu
  rw [add_one_mul] at h_apart
  rw [mul_assoc]
  obtain hσ | hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
  all_goals
    rw [hσ] at hu
    omega

/-- The jumps of a rank-`r` descent pair at an embedding, for a specified Harish–Chandra parameter
and lift weight. -/
noncomputable def descentPairJumps (r t : ℕ) (parameter : InfinitePlace E → ℕ → ℤ)
    (weight : InfinitePlace E → ℕ) (σ : E →+* ℂ) : Multiset ℤ :=
  (Multiset.range r).map fun q : ℕ ↦
    t / 2 - cmSign σ * (parameter (InfinitePlace.mk σ) q + weight (InfinitePlace.mk σ))

variable (hParameter : ∀ v q, parameter v q =
  if q + 1 < k then (k / 2 - 1 - q : ℤ) else h - weight (q + 2 - k) v)
  (hStep : ∀ j v, weight j v = weight 0 v + j * (2 * h))
  (hRank : r + 1 = k + m) (hGap : k + t + 1 ≤ h) (hkt : k ≤ t)

include hParameter hStep hRank hGap hkt in
/-- If the test radius contains the low window and stays below the high window, exactly `m`
entries in the piecewise parameter contribute jumps within that radius. -/
lemma countP_low_weights_descentPair (hk : 0 < k) {j : ℕ} (hj : j ∈ Set.Icc 1 m)
    (σ : E →+* ℂ) {B : ℕ} (hB_ge : 2 * m * (2 * h) ≤ B)
    (hB_lt : B + t < weight j (InfinitePlace.mk σ)) :
    countP (fun u : ℤ ↦ u.natAbs ≤ B) (descentPairJumps r t parameter (weight j) σ) = m := by
  let v := InfinitePlace.mk σ
  have h_iff (q : ℕ) (hq : q ∈ Multiset.range r) :
      (t / 2 - cmSign σ * (parameter v q + weight j v) : ℤ).natAbs ≤ B ↔ k ≤ q + 1 := by
    refine ⟨fun h_le ↦ le_of_not_gt fun h_lt ↦ ?_, fun h_ge ↦ ?_⟩
    · have h_near := abs_descentPair_weight_add_liftWeight_le (σ := σ) hkt h_lt
        (u := t / 2 - cmSign σ * (parameter v q + weight j v)) (w := weight j v)
        (by rw [hParameter, ite_eq_left h_lt])
      exact (lt_natAbs_of_abs_add_liftWeight_le hB_lt h_near).not_ge h_le
    · have h_low := le_natAbs_descentPair_jump_and_le hRank hGap hStep hj σ h_ge (mem_range.1 hq)
        (u := t / 2 - cmSign σ * (parameter v q + weight j v))
        (by rw [hParameter, ite_eq_right h_ge.not_gt])
      exact h_low.2.trans hB_ge
  rw [descentPairJumps, countP_map, filter_congr h_iff, ← Finset.range_val, ← Finset.filter_val, ← Finset.card]
  have h_tail : ((Finset.range r).filter fun q ↦ k ≤ q + 1) = Finset.Ico (k - 1) r := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h_tail, Nat.card_Ico]
  omega

variable [IsTotallyComplex E]

include hParameter hStep hRank hGap hkt in
/-- The jumps from a piecewise Harish–Chandra parameter satisfy the numerical hypotheses on a
main summand. The test radius `2 h²` lies between the two windows. -/
lemma isMainSummandWeights_of_piecewiseParameter (hr : 0 < r) (hk : 0 < k) (hkr : k ≤ r)
    {j : ℕ} (hj : j ∈ Set.Icc 1 m) (hB_ge : 2 * m * (2 * h) ≤ 2 * h ^ 2)
    (hB_lt : ∀ v, 2 * h ^ 2 + t < weight j v) :
    IsMainSummandWeights r t m k h weight r t (descentPairJumps r t parameter (weight j)) := by
  refine
    { rank_mem := ⟨hr, le_rfl⟩
      t_le := le_rfl
      exists_weightIndex := ⟨j, hj.2, fun σ u hu ↦ ?_⟩
      card_small_le σ := ?_
      card_neg_le σ := ?_ }
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 hu
    let v := InfinitePlace.mk σ
    obtain h_ge | h_lt := le_or_gt k (q + 1)
    · exact .inl (le_natAbs_descentPair_jump_and_le hRank hGap hStep hj σ h_ge (mem_range.1 hq)
        (u := t / 2 - cmSign σ * (parameter v q + weight j v))
        (by rw [hParameter, ite_eq_right h_ge.not_gt]))
    · exact .inr (abs_descentPair_weight_add_liftWeight_le (σ := σ) hkt h_lt
        (u := t / 2 - cmSign σ * (parameter v q + weight j v)) (w := weight j v)
        (by rw [hParameter, ite_eq_left h_lt]))
  · rw [countP_low_weights_descentPair hParameter hStep hRank hGap hkt hk hj σ hB_ge (hB_lt _),
      mul_comm]
    exact Nat.mul_le_mul_right m hkr
  · simp only [descentPairJumps, InfinitePlace.mk_conjugate_eq σ, cmSign_star, Units.val_neg]
    let v := InfinitePlace.mk σ
    let f (q : ℕ) : ℤ := t / 2 - cmSign σ * (parameter v q + weight j v)
    let g (q : ℕ) : ℤ := t / 2 - (-cmSign σ : ℤ) * (parameter v q + weight j v)
    have h_sum (q : ℕ) : 0 ≤ f q + g q := by
      dsimp [f, g]
      have ht : 0 ≤ (t : ℤ) / 2 := by positivity
      linarith
    simpa only [Multiset.card_range] using
      countP_neg_map_add_le_card (range r) f g (fun q _ ↦ h_sum q)

omit [IsTotallyComplex E] in
/-- The single jump of the rank-one lift is within `t` of the signed reference weight.
The character weight `c` lies between `w + r - t` and `w`. -/
lemma abs_mainPair_weight_add_liftWeight_le {z r t c w : ℕ} {σ : E →+* ℂ}
    (hz : 1 ≤ z) (hzr : z ≤ r) (hrt : r ≤ t) (hc : c ≤ w) (hc_ge : w + r ≤ c + t) :
    |cmSign σ * ((z : ℤ) - 1 - cmSign σ * c) + w| ≤ t := by
  rw [abs_le]
  obtain hσ | hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
  all_goals
    rw [hσ]
    omega

/-- Bounds on the single Hodge–Tate jump of a rank-one lift. The shifted character weight stays
within the reference window at every infinite place. -/
lemma isMainSummandWeights_of_rankOne {z j : ℕ} (hz : 1 ≤ z) (hzr : z ≤ r) (hzt : 2 * z - 1 ≤ t)
    (hrt : r ≤ t) (hj : j ≤ m) (c : InfinitePlace E → ℕ)
    (hc : ∀ v, c v ≤ weight j v) (hc_ge : ∀ v, weight j v + r ≤ c v + t)
    (hB_lt : ∀ v, 2 * h ^ 2 + t < weight j v) :
    IsMainSummandWeights r t m k h weight 1 (2 * z - 1) fun σ : E →+* ℂ ↦
      {((z : ℤ) - 1 - cmSign σ * c (InfinitePlace.mk σ))} := by
  have h_near (σ : E →+* ℂ) :=
    abs_mainPair_weight_add_liftWeight_le (σ := σ) hz hzr hrt
      (hc (InfinitePlace.mk σ)) (hc_ge (InfinitePlace.mk σ))
  refine
    { rank_mem := ⟨le_rfl, hz.trans hzr⟩
      t_le := hzt
      exists_weightIndex := ⟨j, hj, fun σ u hu ↦ .inr ((mem_singleton.1 hu).symm ▸ h_near σ)⟩
      card_small_le σ := ?_
      card_neg_le σ := ?_ }
  · have h_large := lt_natAbs_of_abs_add_liftWeight_le (hB_lt (InfinitePlace.mk σ)) (h_near σ)
    simp [countP_eq_zero.2, h_large]
  · rw [InfinitePlace.mk_conjugate_eq σ, cmSign_star, Units.val_neg]
    let a : ℤ := (z : ℤ) - 1 - cmSign σ * c (InfinitePlace.mk σ)
    let b : ℤ := (z : ℤ) - 1 - (-cmSign σ : ℤ) * c (InfinitePlace.mk σ)
    have h_sum : 0 ≤ a + b := by
      have hz' : 1 ≤ (z : ℤ) := by exact_mod_cast hz
      dsimp [a, b]
      linarith
    simpa only [map_singleton, card_singleton] using
      countP_neg_map_add_le_card ({()} : Multiset Unit) (fun _ ↦ a) (fun _ ↦ b) (fun _ _ ↦ h_sum)

end GoodTwists.Selmer
