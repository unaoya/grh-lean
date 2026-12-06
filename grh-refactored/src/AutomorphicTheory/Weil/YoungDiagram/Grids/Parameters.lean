module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.GridCentres

/-!
# Parameter correspondence across grid steps

The parameters and signs of a grid node are those of its centre system. A step inserts one
block and relates the parameters by the block rule.
-/

open SchurModule Weil

@[expose] public section


noncomputable section

namespace DiscreteSeries

open Fintype Finset Function

/-- The doubled parameter has the parity of the rank minus one at every grid index. -/
lemma even_gridParamAt_add_card_sub_one {I : Type} [Fintype I] {r t i j o : ℕ} {z : Bool}
    (number : I ≃ Fin r) (h_r : Odd (card I)) (h_t : Odd t)
    (target : ℕ → ℤ) (weight : ℕ → ℕ) (x : GridNodeIndex I t z i j) :
    Even (gridParamAt number t o z i j target weight x + card (GridNodeIndex I t z i j) - 1) := by
  have h_t_mod : t % 2 = 1 := Nat.odd_iff.1 h_t
  have h_rank : card (GridNodeIndex I t z i j) % 2 = (if z then 0 else (i + j + 1) % 2) :=
    card_gridNodeIndex_mod_two h_r h_t z i j
  generalize card (GridNodeIndex I t z i j) = N at h_rank ⊢
  simp only [Int.even_iff, gridParamAt, gridParameterOnBlocks]
  rcases gridBlockEquivAt number t z i j x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- The two families of blocks and the base give distinct doubled entries. -/
lemma injective_gridParameterOnBlocks {r k t weight halfGap o i j : ℕ} {z : Bool}
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) :
    Injective (fun x : (Fin (r + z.toNat) ⊕ Fin i × Fin (t + z.toNat)) ⊕
        Fin j × Fin (t - z.toNat) ↦
      gridParameterOnBlocks t o z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) x) := by
  intro x y hxy
  have h_decreasing := strictAnti_targetParameterAt k weight halfGap (by omega)
  let entry (x : (Fin (r + z.toNat) ⊕ Fin i × Fin (t + z.toNat)) ⊕
      Fin j × Fin (t - z.toNat)) : ℤ :=
    x.elim
      (Sum.elim (fun n : Fin (r + z.toNat) ↦ 2 * targetParameterAt k weight halfGap n + z.toNat)
        fun (l, b) ↦ 2 * liftWeightAt weight halfGap (l + 1) + (t + z.toNat : ℕ) - 1 - 2 * b)
      fun (l, b) ↦ 2 * -liftWeightAt weight halfGap (o + l + 1) + (t - z.toNat : ℕ) - 1 - 2 * b
  have h_index (l : ℕ) : l + 1 + o = o + l + 1 := by omega
  have h_eq : entry x = entry y := by
    cases z with
    | false =>
      simpa only [entry, gridParameterOnBlocks_false, h_index, Bool.toNat_false, Nat.add_zero,
        Nat.sub_zero, Nat.cast_zero, add_zero, mul_neg, neg_mul, sub_left_inj] using hxy
    | true =>
      have h_entry (u : _) : entry u =
          gridParameterOnBlocks t o true (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) u := by
        rcases u with (n | ⟨l, b⟩) | ⟨l, b⟩
        · simp [entry, gridParameterOnBlocks_true]
        · simp [entry, gridParameterOnBlocks_true]
        · have ht : 1 ≤ t := by have := b.isLt; omega
          simp [entry, gridParameterOnBlocks_true, Nat.cast_sub ht, h_index]
      exact (h_entry x).trans (hxy.trans (h_entry y).symm)
  dsimp only [entry] at h_eq
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_base (n n' : ℕ) (h_row : targetParameterAt k weight halfGap n =
      targetParameterAt k weight halfGap n') : n = n' := h_decreasing.injective h_row
  have h_stem (n : ℕ) : 2 * targetParameterAt k weight halfGap n ≤ k :=
    two_mul_targetParameterAt_le k weight halfGap n
  have h_centre (l : ℕ) : 2 * halfGap ≤ liftWeightAt weight halfGap (l + 1) :=
    two_mul_halfGap_le_liftWeightAt_succ weight halfGap l
  have h_apart (l l' : ℕ)
      (h_near : |(liftWeightAt weight halfGap (l + 1) - liftWeightAt weight halfGap (l' + 1) : ℤ)| <
        2 * halfGap) : l = l' := by
    have h_lt : l < l' → liftWeightAt weight halfGap (l + 1) + 2 * halfGap ≤
        liftWeightAt weight halfGap (l' + 1) :=
      fun h_lt ↦ liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
    have h_gt : l' < l → liftWeightAt weight halfGap (l' + 1) + 2 * halfGap ≤
        liftWeightAt weight halfGap (l + 1) :=
      fun h_gt ↦ liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
    rw [abs_lt] at h_near
    omega
  have h_far (n l : ℕ) :
      (halfGap : ℤ) ≤ targetParameterAt k weight halfGap n + liftWeightAt weight halfGap (l + 1) ∨
        targetParameterAt k weight halfGap n + liftWeightAt weight halfGap (l + 1) ≤ -(halfGap : ℤ) :=
    (lt_or_ge n (positiveRankAt k (l + 1))).imp
      (halfGap_le_targetParameterAt_add_liftWeightAt (by omega) (h_centre l))
      (targetParameterAt_add_liftWeightAt_le_neg_halfGap h_k)
  revert h_eq
  rcases x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    rcases y with (⟨n', hn'⟩ | ⟨⟨l', hl'⟩, b', hb'⟩) | ⟨⟨l', hl'⟩, b', hb'⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq]
  · grind only [h_base n n']
  · grind only [h_stem n, h_centre l']
  · grind only [h_far n (o + l')]
  · grind only [h_stem n', h_centre l]
  · grind [h_apart l l']
  · grind only [h_centre l, h_centre (o + l')]
  · grind only [h_far n' (o + l)]
  · grind only [h_centre l', h_centre (o + l)]
  · grind [h_apart (o + l) (o + l')]

/-- Differently signed grid entries are separated by twice the full gap. -/
lemma two_mul_gap_le_abs_gridParameterOnBlocks_sub {r k t weight halfGap o i j : ℕ} {z : Bool}
    (h_r : Odd r) (h_sizes : k + t + 1 ≤ halfGap)
    (h_weight : 2 * (2 * halfGap) ≤ liftWeightAt weight halfGap 1)
    {x y : (Fin (r + z.toNat) ⊕ Fin i × Fin (t + z.toNat)) ⊕ Fin j × Fin (t - z.toNat)}
    (h_sign : gridSignsOnBlocks k o j x ≠ gridSignsOnBlocks k o j y) :
    (2 * (2 * halfGap) : ℤ) ≤
      |gridParameterOnBlocks t o z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) x -
        gridParameterOnBlocks t o z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) y| := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_decreasing := strictAnti_targetParameterAt k weight halfGap (by omega)
  have h_centre (l : ℕ) : 2 * (2 * halfGap) ≤ liftWeightAt weight halfGap (l + 1) := by
    have h_mono : liftWeightAt weight halfGap 1 ≤ liftWeightAt weight halfGap (l + 1) := by
      simpa only [zero_mul, add_zero] using
        liftWeightAt_add_mul_gap_le weight halfGap (a := 1) (b := l + 1) (c := 0) (by omega)
    exact h_weight.trans h_mono
  wlog h_neg : gridSignsOnBlocks k o j x ≠ 1 generalizing x y with h_main
  · rw [abs_sub_comm]
    exact h_main h_sign.symm (by grind)
  obtain ⟨n, hx⟩ : ∃ n : Fin (r + z.toNat), x = .inl (.inl n) := by
    rcases x with (n | p) | p <;> simp_all [gridSignsOnBlocks]
  subst x
  let lowering := (gridCentresAt r t 0 z (targetParameterAt k weight halfGap)
    (liftWeightAt weight halfGap)).lowering (AdmissibleData.gridBlocks o i j)
  rw [← add_sub_add_right_eq_sub _ _ lowering]
  simp only [lowering, gridParameterOnBlocks_add_lowering _ _ h_r h_decreasing.injective]
  rcases y with (n' | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    simp only [gridSignsOnBlocks, Sum.elim_inl, Sum.elim_inr, le_abs] at h_sign h_neg ⊢
  · have h_far : (2 * halfGap : ℤ) ≤
        |targetParameterAt k weight halfGap n - targetParameterAt k weight halfGap n'| :=
      two_mul_halfGap_le_abs_targetParameterAt_sub (by omega) fun h_eq ↦ h_sign (by rw [h_eq])
    grind
  · have h_stem := two_mul_targetParameterAt_le k weight halfGap n
    have h_w := h_centre l
    omega
  · have h_far : (3 * halfGap : ℤ) ≤
        |targetParameterAt k weight halfGap n + liftWeightAt weight halfGap (o + l + 1)| :=
      three_mul_halfGap_le_abs_targetParameterAt_add_liftWeightAt hl (by omega) (h_centre (o + l)) h_neg
    grind

/-- The doubled parameter of a grid node has full gap `2 * halfGap` for its signs. -/
lemma hasGap_gridParamAt {I : Type} [Fintype I] {r k t weight halfGap o i j : ℕ} {z : Bool}
    (number : I ≃ Fin r) (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap)
    (h_r : Odd r) (h_t : Odd t) (h_weight : 2 * (2 * halfGap) ≤ liftWeightAt weight halfGap 1) :
    (toHCParam (gridSignsAt number k t o z i j)
      (gridParamAt number t o z i j (targetParameterAt k weight halfGap)
        (liftWeightAt weight halfGap))).HasGap (2 * halfGap) where
  injective := (injective_gridParameterOnBlocks h_k h_sizes).comp
    (gridBlockEquivAt number t z i j).injective
  parity := by
    have h_card : card I = r := by simpa using Fintype.card_congr number
    exact even_gridParamAt_add_card_sub_one number (h_card.symm ▸ h_r) h_t _ _
  gap _ _ h_sign := by
    simpa only [toHCParam, gridParamAt, Nat.cast_mul, Nat.cast_ofNat] using
      two_mul_gap_le_abs_gridParameterOnBlocks_sub h_r h_sizes h_weight h_sign

/-- The sign of an entry counts the omitted centres above or below it, with the grid offset. -/
lemma gridSignsOnBlocks_eq_gridCentresAt_sign {r k t m weight halfGap o i j : ℕ} {z : Bool}
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m) (h_r : Odd r)
    (hj : o + j ≤ m) (h_zero : o = 0 ∨ i = 0)
    (x : (Fin (r + z.toNat) ⊕ Fin i × Fin (t + z.toNat)) ⊕ Fin j × Fin (t - z.toNat)) :
    gridSignsOnBlocks k o j x = (-1) ^ o *
      (gridCentresAt r t m z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)).sign
        (AdmissibleData.gridBlocks o i j)
        (gridParameterOnBlocks t o z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) x +
          (gridCentresAt r t m z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)).lowering
            (AdmissibleData.gridBlocks o i j)) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_decreasing := strictAnti_targetParameterAt k weight halfGap (by omega)
  have h_centre (l : ℕ) : 2 * halfGap ≤ liftWeightAt weight halfGap (l + 1) :=
    two_mul_halfGap_le_liftWeightAt_succ weight halfGap l
  rw [gridParameterOnBlocks_add_lowering _ _ h_r h_decreasing.injective, gridSignsOnBlocks]
  rcases x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply]
  · -- A base entry lies below the down centres with number less than `n + 1 - k`.
    refine entrySign_eq_mul_gridCentresAt_sign (r := r) (t := t) z
      (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
      (by omega) (fun l' _ ↦ ?_) fun l' _ ↦ ?_
    · have h_stem := two_mul_targetParameterAt_le k weight halfGap n
      have h_w := h_centre l'
      omega
    · have h_above : n < k + (l' + 1) - 1 →
          (halfGap : ℤ) ≤ targetParameterAt k weight halfGap n + liftWeightAt weight halfGap (l' + 1) :=
        halfGap_le_targetParameterAt_add_liftWeightAt (by omega) (h_centre l')
      have h_below : k + (l' + 1) - 1 ≤ n →
          targetParameterAt k weight halfGap n + liftWeightAt weight halfGap (l' + 1) ≤ -(halfGap : ℤ) :=
        targetParameterAt_add_liftWeightAt_le_neg_halfGap h_k
      omega
  · -- An up block lies above all down centres, with offset zero.
    obtain rfl : o = 0 := by omega
    have h_sign : AdmissibleData.entrySign 0 j 0 = 1 := by simp [AdmissibleData.entrySign_eq_neg_one_pow]
    refine h_sign.symm.trans (entrySign_eq_mul_gridCentresAt_sign (r := r) (t := t) z
      (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
      m.zero_le (fun l' hl' ↦ ?_) fun l' _ ↦ ?_)
    · have h_far : liftWeightAt weight halfGap (l + 1) + 2 * halfGap ≤
          liftWeightAt weight halfGap (l' + 1) :=
        liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
      omega
    · have h_w := h_centre l
      omega
  · -- The omitted down centres above a down block are those before the offset.
    have h_sign : AdmissibleData.entrySign o j o = 1 := by simp [AdmissibleData.entrySign_eq_neg_one_pow, ← two_mul]
    refine h_sign.symm.trans (entrySign_eq_mul_gridCentresAt_sign (r := r) (t := t) z
      (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
      (by omega) (fun l' _ ↦ ?_) fun l' hl' ↦ ?_)
    · have h_w := h_centre l'
      omega
    · have h_lt : l' < o + l → liftWeightAt weight halfGap (l' + 1) + 2 * halfGap ≤
          liftWeightAt weight halfGap (o + l + 1) :=
        fun h_lt ↦ liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
      have h_gt : o + l < l' → liftWeightAt weight halfGap (o + l + 1) + 2 * halfGap ≤
          liftWeightAt weight halfGap (l' + 1) :=
        fun h_gt ↦ liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
      rw [mem_Ico] at hl'
      omega

/-- The entries and signs of the grid node are those of its blocks in the centre system. -/
lemma hasBlockEntriesAndSigns_gridParamAt {I : Type} [Fintype I] {r k t m weight halfGap o i j : ℕ}
    {z : Bool} (number : I ≃ Fin r) (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap)
    (h_rank : r + 1 = k + m) (h_r : Odd r) (hj : o + j ≤ m) (h_zero : o = 0 ∨ i = 0) :
    (gridCentresAt r t m z (targetParameterAt k weight halfGap)
      (liftWeightAt weight halfGap)).HasBlockEntriesAndSigns (AdmissibleData.gridBlocks o i j) ((-1) ^ o)
        (toHCParam (gridSignsAt number k t o z i j)
          (gridParamAt number t o z i j (targetParameterAt k weight halfGap)
            (liftWeightAt weight halfGap))) := by
  have h_decreasing := strictAnti_targetParameterAt k weight halfGap (by omega)
  refine ⟨?_, ?_, fun x ↦ gridSignsOnBlocks_eq_gridCentresAt_sign h_k h_sizes h_rank h_r hj h_zero
    (gridBlockEquivAt number t z i j x)⟩
  · have h_card : Fintype.card I = r := by simpa using Fintype.card_congr number
    rw [card_gridNodeIndex, h_card, CentreSystem.rank,
      card_stem_gridCentresAt r t m z _ _ h_decreasing.injective]
    simp [AdmissibleData.gridBlocks, gridCentresAt, gridCentresOn, add_assoc]
  · have h_shift (p : ℕ → Prop) :
        (∃ l : ℕ, (o ≤ l ∧ l < o + j) ∧ p l) ↔ ∃ l < j, p (o + l) :=
      ⟨fun ⟨l, hl, hp⟩ ↦ ⟨l - o, by grind⟩, fun ⟨l, h_lt, hp⟩ ↦ ⟨o + l, by omega, hp⟩⟩
    ext y
    simp only [toHCParam, gridParamAt, gridParameterOnBlocks_add_lowering _ _ h_r h_decreasing.injective,
      mem_image, mem_univ, true_and]
    rw [(gridBlockEquivAt number t z i j).exists_congr_left]
    simp [CentreSystem.entries, CentreSystem.block, gridCentresAt, gridCentresOn, AdmissibleData.gridBlocks,
      mem_centredBlock, Fin.exists_iff, h_shift, or_assoc, eq_comm (a := y)]

/-- Complementing the grid flag gives the down centre plus the rank rounded down.
For the true grid the rank is even, so its two roundings coincide. -/
lemma gridWeightAt_not_eq_downCentre_add_half_rank {I : Type} [Fintype I]
    {r t m : ℕ} (h_base : Odd (card I)) (h_t : Odd t) (z : Bool)
    (target : ℕ → ℤ) (weight : ℕ → ℕ) (l i j : ℕ) :
    gridWeightAt (!z) (card (GridNodeIndex I t z i j)) (weight (l + 1)) =
      (gridCentresAt r t m z target weight).centre (.inr l) +
        (card (GridNodeIndex I t z i j) : ℤ) / 2 := by
  have h_parity := card_gridNodeIndex_mod_two h_base h_t z i j
  simp only [gridWeightAt, gridCentresAt, gridCentresOn, Sum.elim_inr]
  generalize card (GridNodeIndex I t z i j) = rank at h_parity ⊢
  cases z <;> simp at h_parity ⊢ <;> omega

/-- Inserting the last down block gives the block rule with the weight at its centre. -/
lemma isBlockRule_grid_insert_last {I : Type} [Fintype I]
    {r k t m weight halfGap o i j : ℕ} (number : I ≃ Fin r) (z : Bool)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m)
    (h_r : Odd r) (h_t : Odd t) (hi : i ≤ m) (hj : j + 1 + o ≤ m) (h_zero : o = 0 ∨ i = 0)
    (h_sep : 500 * (card (GridNodeIndex I t z i j) + card (GridNodeIndex I t z i (j + 1))) ^ 3 ≤
      2 * halfGap - t - 2) :
    IsBlockRule
      (gridWeightAt (!z) (card (GridNodeIndex I t z i j)) (liftWeightAt weight halfGap (j + o + 1)))
      (gridWeightAt (!z) (card (GridNodeIndex I t z i (j + 1)))
        (liftWeightAt weight halfGap (j + o + 1)))
      (toHCParam (gridSignsAt number k t o z i j)
        (gridParamAt number t o z i j (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap)))
      (toHCParam (gridSignsAt number k t o z i (j + 1))
        (gridParamAt number t o z i (j + 1) (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap))) := by
  let X := gridCentresAt r t m z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
  have h_param (b : ℕ) (hb : b ≤ j + 1) :
      X.HasBlockEntriesAndSigns (AdmissibleData.gridBlocks o i b) ((-1) ^ o)
        (toHCParam (gridSignsAt number k t o z i b)
          (gridParamAt number t o z i b (targetParameterAt k weight halfGap)
            (liftWeightAt weight halfGap))) :=
    hasBlockEntriesAndSigns_gridParamAt (weight := weight) number h_k h_sizes h_rank h_r
      (by omega) h_zero
  have h_centre : .inr (j + o) ∈ X.centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  have h_card : card I = r := by simpa using Fintype.card_congr number
  have h_weight := gridWeightAt_not_eq_downCentre_add_half_rank (I := I) (r := r) (m := m)
    (h_card.symm ▸ h_r) h_t z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
  rw [h_weight, h_weight]
  exact (h_param j j.le_succ).isBlockRule_insert_of_down (h_param (j + 1) le_rfl)
    (AdmissibleData.gridBlocks_succ_right o i j)
    (isSeparated_gridCentresAt (r := r) (m := m) (weight := weight) z h_k h_sizes h_r h_t)
    (gridBlocks_subset_gridCentresAt (r := r) (t := t) z
      (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) hi (by omega))
    h_centre (by simp [AdmissibleData.gridBlocks, add_comm]) h_sep rfl

/-- Inserting the first down block of an interval gives the block rule for the negated parameters. -/
lemma isBlockRule_neg_grid_insert_first {I : Type} [Fintype I]
    {r k t m weight halfGap i j : ℕ} (number : I ≃ Fin r) (z : Bool)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m)
    (h_r : Odd r) (h_t : Odd t) (hij : i + j < m)
    (h_sep : 500 * (card (GridNodeIndex I t z 0 j) + card (GridNodeIndex I t z 0 (j + 1))) ^ 3 ≤
      2 * halfGap - t - 2) :
    let l := gridParamAt number t (i + 1) z 0 j (targetParameterAt k weight halfGap)
      (liftWeightAt weight halfGap)
    let l' := gridParamAt number t i z 0 (j + 1) (targetParameterAt k weight halfGap)
      (liftWeightAt weight halfGap)
    IsBlockRule
      (card (GridNodeIndex I t z 0 j) -
        gridWeightAt (!z) (card (GridNodeIndex I t z 0 j)) (liftWeightAt weight halfGap (i + 1)))
      (card (GridNodeIndex I t z 0 (j + 1)) -
        gridWeightAt (!z) (card (GridNodeIndex I t z 0 (j + 1))) (liftWeightAt weight halfGap (i + 1)))
      (toHCParam (gridSignsAt number k t (i + 1) z 0 j) (-l))
      (toHCParam (gridSignsAt number k t i z 0 (j + 1)) (-l')) := by
  let X := gridCentresAt r t m z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
  let l := gridParamAt number t (i + 1) z 0 j (targetParameterAt k weight halfGap)
    (liftWeightAt weight halfGap)
  let l' := gridParamAt number t i z 0 (j + 1) (targetParameterAt k weight halfGap)
    (liftWeightAt weight halfGap)
  -- The offset changes the common sign by `-1` on the smaller node.
  have h_small : X.HasBlockEntriesAndSigns (AdmissibleData.gridBlocks (i + 1) 0 j) ((-1) ^ i)
      (toHCParam (-gridSignsAt number k t (i + 1) z 0 j) l) := by
    simpa only [pow_succ, mul_neg_one, neg_neg] using!
      (hasBlockEntriesAndSigns_gridParamAt (weight := weight) (o := i + 1) (j := j)
        number h_k h_sizes h_rank h_r (by omega) (.inr rfl)).neg_signs
  have h_large : X.HasBlockEntriesAndSigns (AdmissibleData.gridBlocks i 0 (j + 1)) ((-1) ^ i)
      (toHCParam (gridSignsAt number k t i z 0 (j + 1)) l') :=
    hasBlockEntriesAndSigns_gridParamAt (weight := weight) number h_k h_sizes h_rank h_r
      (by omega) (.inr rfl)
  have h_centre : .inr i ∈ X.centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  have h_rule := h_small.isBlockRule_insert_of_down h_large
    (AdmissibleData.gridBlocks_succ_right_eq_insert_first i 0 j)
    (isSeparated_gridCentresAt (r := r) (m := m) (weight := weight) z h_k h_sizes h_r h_t)
    (gridBlocks_subset_gridCentresAt (r := r) (t := t) z
      (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) m.zero_le (by omega))
    h_centre (by simp [AdmissibleData.gridBlocks]) h_sep rfl
  have h_signs : - -gridSignsAt number k t (i + 1) z 0 j = gridSignsAt number k t (i + 1) z 0 j := by
    funext x
    simp only [Pi.neg_apply, neg_neg]
  have h_neg := h_rule.neg
  rw [h_signs] at h_neg
  have h_card : card I = r := by simpa using Fintype.card_congr number
  have h_weight := gridWeightAt_not_eq_downCentre_add_half_rank (I := I) (r := r) (m := m)
    (h_card.symm ▸ h_r) h_t z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
  rw [h_weight, h_weight]
  exact h_neg

/-- Inserting the next up block gives the block rule for the negated parameters and the
weights rounded up at both ranks. -/
lemma isBlockRule_neg_grid_insert_up {I : Type} [Fintype I]
    {r k t m weight halfGap i j : ℕ} (number : I ≃ Fin r) (z : Bool)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m)
    (h_r : Odd r) (h_t : Odd t) (hi : i + 1 ≤ m) (hj : j ≤ m)
    (h_sep : 500 * (card (GridNodeIndex I t z i j) + card (GridNodeIndex I t z (i + 1) j)) ^ 3 ≤
      2 * halfGap - t - 2) :
    IsBlockRule
      (gridWeightAt z (card (GridNodeIndex I t z i j)) (liftWeightAt weight halfGap (i + 1)))
      (gridWeightAt z (card (GridNodeIndex I t z (i + 1) j)) (liftWeightAt weight halfGap (i + 1)))
      (toHCParam (gridSignsAt number k t 0 z i j)
        (-gridParamAt number t 0 z i j (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap)))
      (toHCParam (gridSignsAt number k t 0 z (i + 1) j)
        (-gridParamAt number t 0 z (i + 1) j (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap))) := by
  let X := gridCentresAt r t m z (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap)
  -- In grid `Ỹ` the ranks are even, so the two roundings agree.
  have h_card : card I = r := by simpa using Fintype.card_congr number
  have h_weight (a : ℕ) :
      gridWeightAt z (card (GridNodeIndex I t z a j)) (liftWeightAt weight halfGap (i + 1)) =
        -X.centre (.inl i) + ((card (GridNodeIndex I t z a j) : ℤ) + 1) / 2 := by
    simp only [gridWeightAt, X, gridCentresAt, gridCentresOn, Sum.elim_inl]
    have h_parity := card_gridNodeIndex_mod_two (I := I) (h_card.symm ▸ h_r) h_t z a j
    grind
  have h_param (a : ℕ) :
      X.HasBlockEntriesAndSigns (AdmissibleData.gridBlocks 0 a j) ((-1) ^ 0)
        (toHCParam (gridSignsAt number k t 0 z a j)
          (gridParamAt number t 0 z a j (targetParameterAt k weight halfGap)
            (liftWeightAt weight halfGap))) :=
    hasBlockEntriesAndSigns_gridParamAt (weight := weight) number h_k h_sizes h_rank h_r
      (by omega) (.inl rfl)
  rw [h_weight, h_weight]
  exact (h_param i).isBlockRule_neg_insert_of_up (h_param (i + 1))
    (AdmissibleData.gridBlocks_succ_left 0 i j)
    (isSeparated_gridCentresAt (r := r) (m := m) (weight := weight) z h_k h_sizes h_r h_t)
    (gridBlocks_subset_gridCentresAt (r := r) (t := t) z
      (targetParameterAt k weight halfGap) (liftWeightAt weight halfGap) (by omega) (by omega))
    (inl_mem_disjSum.2 (mem_range.2 hi)) (by simp [AdmissibleData.gridBlocks]) h_sep rfl

/-- The separation bound for a pair of grid nodes follows from the rank
bound at the last column stage. -/
lemma mul_card_gridNodeIndex_add_pow_three_le
    {I : Type} [Fintype I] {k t m gap i j i' j' : ℕ} {z : Bool}
    (h_rank : card I + 1 = k + m) (hi : i ≤ m) (hj : j ≤ m) (hi' : i' ≤ m) (hj' : j' ≤ m)
    (h_size : 500 * (2 * columnStageRank k t m + 2 * columnStageRank k t m) ^ 3 + t + 2 ≤ gap) :
    500 * (card (GridNodeIndex I t z i j) + card (GridNodeIndex I t z i' j')) ^ 3 ≤ gap - t - 2 := by
  grw [card_gridNodeIndex_le_two_mul_columnStageRank z h_rank hi hj,
    card_gridNodeIndex_le_two_mul_columnStageRank z h_rank hi' hj']
  omega

end DiscreteSeries

end
