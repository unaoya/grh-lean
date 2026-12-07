module

public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis

/-!
# Parameter correspondence for descent pairs with an inserted block

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open Exchange

noncomputable section

namespace DiscreteSeries

open Exchange Finset Fintype

/-- The negative part of the interval numbering at stage `j` has length `m - j`
when the basis has size `k + m - 1`. -/
lemma negCount_signsWAt_of_rank_add_one {I : Type} [Fintype I] {r k m j : ℕ}
    (number : I ≃ Fin r) (h_rank : r + 1 = k + m) (hj₀ : 1 ≤ j) (hj : j ≤ m) :
    negCount (signsWAt number k j) = m - j := by
  have h_neg (x : I) : signsWAt number k j x = -1 ↔
      (number x : ℕ) ∈ Ico (positiveRankAt k j) r := by
    simp [signsWAt, (number x).isLt]
  rw [negCount, Fintype.card_subtype, card_filter_of_equiv_fin_mem_Ico number _ _ h_neg le_rfl,
    positiveRankAt]
  omega

end DiscreteSeries

namespace ThetaLift.DescentPair

open Finset Fintype NumberField

variable {E m n : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m] [Fintype n]

/-- If only the reflected negative columns occur above height `a` and they all occur there, the
total number of columns above that height is the total number of negative columns. -/
lemma sum_columnCount_Ioo_eq_sum_colsMinus
    (O : DescentPair E m n) (τ : InfinitePlace E) (a : ℕ)
    (h_plus : ∀ i ∈ Ioo a (card n), O.colsPlus τ i = 0)
    (h_minus : ∀ i ∈ Ico 1 (card n), i ≤ a → O.colsMinus τ (card n - i) = 0) :
    ∑ i ∈ Ioo a (card n), O.columnCount τ i = ∑ i ∈ Ico 1 (card n), O.colsMinus τ i := by
  calc ∑ i ∈ Ioo a (card n), O.columnCount τ i
    _ = ∑ i ∈ Ico 1 (card n), O.colsMinus τ (card n - i) := by
      refine sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro i hi
        simp only [mem_Ioo, mem_Ico] at *
        omega
      · intro i hi
        rw [mem_sdiff, mem_Ico, mem_Ioo] at hi
        exact h_minus i (mem_Ico.2 hi.1) (by omega)
      · intro i hi
        simp [DescentPair.columnCount, mixedWeight, h_plus i hi]
    _ = ∑ i ∈ Ico 1 (card n), O.colsMinus τ i := by
      rw [sum_Ico_reflect (O.colsMinus τ) 1 (le_refl (card n)).step]
      simp

/-- A predecessor entry at or below the cut gives `positiveColumnCounts ς cut i = 0`. -/
lemma _root_.SchurModule.positiveColumnCounts_eq_zero_of_pred_le_cut {ς : ℕ → ℤ} {cut : ℤ} {i : ℕ}
    (hi : ς (i - 1) ≤ cut) : positiveColumnCounts ς cut i = 0 := by
  rw [positiveColumnCounts_apply, Int.toNat_eq_zero]
  have h_max : cut ≤ ς i ⊔ cut := le_sup_right
  omega

/-- An entry at or above the cut gives `negativeColumnCounts ς cut rank i = 0`. -/
private lemma negativeColumnCounts_eq_zero_of_cut_le_entry {ς : ℕ → ℤ} {cut : ℤ} {rank i : ℕ}
    (hi : cut ≤ ς (rank - i)) : negativeColumnCounts ς cut rank i = 0 := by
  rw [negativeColumnCounts_apply, Int.toNat_eq_zero]
  have h_min : ς (rank - i - 1) ⊓ cut ≤ cut := inf_le_right
  omega

/-- `doubledHCParameterWithInsertedBlock rank a t centre stem p =
rank - 2 * a + 2 * offset p`, where `offset p` reads the shifted stem outside the inserted
block and runs from `t / 2` down by steps of one within the block. -/
def _root_.DiscreteSeries.doubledHCParameterWithInsertedBlock
    (rank a t : ℕ) (centre : ℤ) (stem : ℕ → ℤ) (p : ℕ) : ℤ :=
  (rank : ℤ) - 2 * a +
    2 * (if p < a then stem p - centre
         else if p < a + t then (t : ℤ) / 2 - (p - (a : ℤ))
         else stem (p - t) - centre)

/-- Subtracting `rank - 2 * a - 2 * centre` gives the doubled stem entries and the
inserted length-`t` block centred at `2 * centre` for odd `t`. -/
lemma _root_.DiscreteSeries.doubledHCParameterWithInsertedBlock_sub_offset
    (rank a t : ℕ) (centre : ℤ) (stem : ℕ → ℤ) (p : ℕ) (ht : Odd t) :
    doubledHCParameterWithInsertedBlock rank a t centre stem p - ((rank : ℤ) - 2 * a - 2 * centre) =
      if p < a then 2 * stem p
      else if p < a + t then 2 * centre + t - 1 - 2 * (p - a : ℕ)
      else 2 * stem (p - t) := by
  have h_parity : t % 2 = 1 := Nat.odd_iff.1 ht
  unfold doubledHCParameterWithInsertedBlock
  split_ifs <;> omega

/-- The positive columns vanish at heights `i > a` and the reflected negative columns
vanish at heights `i < a + t` when the stem is separated from the inserted block. -/
private lemma columnCounts_vanish_outside_insertedBlock
    [WeilData E] [DecidableEq n] (O : DescentPair E m n) (τ : InfinitePlace E) (a t : ℕ) (ς : ℕ → ℤ)
    (h_card : card n = card m + t) (ha : 0 < a)
    (h_far : ∀ q, if q < a then (t : ℤ) / 2 < ς q - O.weight τ
      else ς q - O.weight τ < -((t : ℤ) / 2))
    (h_columns : O.colsPlus τ = positiveColumnCounts ς ((t : ℤ) / 2 + O.weight τ) ∧
      O.colsMinus τ = negativeColumnCounts ς (O.weight τ - (t : ℤ) / 2) (card m)) :
    (∀ {i : ℕ}, a < i → O.colsPlus τ i = 0) ∧
      (∀ {i : ℕ}, i < a + t → O.colsMinus τ (card n - i) = 0) := by
  constructor
  · intro i hi
    rw [congrFun h_columns.1 i]
    apply positiveColumnCounts_eq_zero_of_pred_le_cut
    have h_far_left := h_far (i - 1)
    rw [ite_eq_right (by omega)] at h_far_left
    omega
  · intro i hi
    rw [congrFun h_columns.2 (card n - i)]
    apply negativeColumnCounts_eq_zero_of_cut_le_entry
    have h_far_right := h_far (card m - (card n - i))
    rw [ite_eq_left (by omega)] at h_far_right
    omega

/-- The inserted parameter satisfies `L p = L (p + 1) + 2 * O.columnCount τ (p + 1) + 2`
at adjacent entries, with `L = doubledHCParameterWithInsertedBlock (card m) a t (O.weight τ) ς`. -/
private lemma doubledHCParameterWithInsertedBlock_step
    [WeilData E] [DecidableEq n] (O : DescentPair E m n) (τ : InfinitePlace E) (a t : ℕ) (ς : ℕ → ℤ)
    (h_card : card n = card m + t) (ha : a ∈ Ioc 0 (card m)) (h_odd : Odd t)
    (h_anti : StrictAnti ς)
    (h_far : ∀ q, if q < a then (t : ℤ) / 2 < ς q - O.weight τ
      else ς q - O.weight τ < -((t : ℤ) / 2))
    (h_colsPlus : O.colsPlus τ = positiveColumnCounts ς ((t : ℤ) / 2 + O.weight τ))
    (h_colsMinus : O.colsMinus τ = negativeColumnCounts ς (O.weight τ - (t : ℤ) / 2) (card m))
    {p : ℕ} (hp : p + 1 < card n) :
    doubledHCParameterWithInsertedBlock (card m) a t (O.weight τ) ς p =
      doubledHCParameterWithInsertedBlock (card m) a t (O.weight τ) ς (p + 1) +
        2 * O.columnCount τ (p + 1) + 2 := by
  let L := doubledHCParameterWithInsertedBlock (card m) a t (O.weight τ) ς
  suffices h_step : L p = L (p + 1) + 2 * O.columnCount τ (p + 1) + 2 from h_step
  rw [mem_Ioc] at ha
  have ht : 0 < t := h_odd.pos
  have h_twice : 2 * ((t : ℤ) / 2) = (t : ℤ) - 1 := by
    have h_parity : t % 2 = 1 := Nat.odd_iff.1 h_odd
    omega
  obtain ⟨h_plus, h_minus⟩ := O.columnCounts_vanish_outside_insertedBlock τ a t ς h_card ha.1
    h_far ⟨h_colsPlus, h_colsMinus⟩
  simp only [DescentPair.columnCount, mixedWeight]
  by_cases h_above : p < a
  · -- Above the block, the positive columns measure the step to the next entry or to the block.
    rw [h_minus (by omega), congrFun h_colsPlus (p + 1), positiveColumnCounts_apply, Nat.add_sub_cancel]
    have h_first := h_far p
    rw [ite_eq_left h_above] at h_first
    have h_next := h_far (p + 1)
    by_cases h_next_above : p + 1 < a
    · rw [ite_eq_left h_next_above] at h_next
      have h_order := h_anti p.lt_add_one
      simp only [L, doubledHCParameterWithInsertedBlock, ite_eq_left h_above,
        ite_eq_left h_next_above, Nat.add_zero, max_eq_left (by omega : (t : ℤ) / 2 + O.weight τ ≤ ς (p + 1)),
        Int.toNat_of_nonneg (by omega : 0 ≤ ς p - ς (p + 1) - 1)]
      omega
    · rw [ite_eq_right h_next_above] at h_next
      simp only [L, doubledHCParameterWithInsertedBlock, ite_eq_left h_above, ite_eq_right h_next_above,
        ite_eq_left (by omega : p + 1 < a + t), Nat.add_zero,
        max_eq_right (by omega : ς (p + 1) ≤ (t : ℤ) / 2 + O.weight τ),
        Int.toNat_of_nonneg (by omega : 0 ≤ ς p - ((t : ℤ) / 2 + O.weight τ) - 1)]
      omega
  -- The negative columns vanish within the block and measure the remaining steps below it.
  rw [h_plus (by omega), Nat.zero_add]
  by_cases h_next_inside : p + 1 < a + t
  · simp only [L, doubledHCParameterWithInsertedBlock, ite_eq_right h_above,
      ite_eq_right (by omega : ¬p + 1 < a), ite_eq_left (by omega : p < a + t), ite_eq_left h_next_inside, h_minus h_next_inside]
    omega
  rw [congrFun h_colsMinus (card n - (p + 1)), negativeColumnCounts_apply,
    (by omega : card m - (card n - (p + 1)) = p + 1 - t),
    (by omega : p + 1 - t - 1 = p - t)]
  have h_next := h_far (p + 1 - t)
  rw [ite_eq_right (by omega)] at h_next
  have h_first := h_far (p - t)
  by_cases h_inside : p < a + t
  · rw [ite_eq_left (by omega)] at h_first
    simp only [L, doubledHCParameterWithInsertedBlock, ite_eq_right h_above,
      ite_eq_right (by omega : ¬p + 1 < a), ite_eq_left h_inside, ite_eq_right h_next_inside,
      min_eq_right (by omega : O.weight τ - (t : ℤ) / 2 ≤ ς (p - t)),
      Int.toNat_of_nonneg (by omega : 0 ≤ O.weight τ - (t : ℤ) / 2 - ς (p + 1 - t) - 1)]
    omega
  · rw [ite_eq_right (by omega)] at h_first
    have h_order : ς (p + 1 - t) < ς (p - t) := h_anti (by omega)
    simp only [L, doubledHCParameterWithInsertedBlock, ite_eq_right h_above,
      ite_eq_right (by omega : ¬p + 1 < a), ite_eq_right h_inside, ite_eq_right h_next_inside,
      min_eq_left (by omega : ς (p - t) ≤ O.weight τ - (t : ℤ) / 2),
      Int.toNat_of_nonneg (by omega : 0 ≤ ς (p - t) - ς (p + 1 - t) - 1)]
    omega

/-- `hcParameter O.columnCount O.detExp (card n) τ p` equals the doubled stem parameter
with the block of length `t` inserted at `a`, in the standard normalization of `O`. -/
lemma hcParameter_eq_doubledHCParameterWithInsertedBlock
    [WeilData E] [DecidableEq n] (O : DescentPair E m n) (τ : InfinitePlace E) (a t : ℕ) (ς : ℕ → ℤ)
    (h_rank : card n = card m + t ∧ a ∈ Ioc 0 (card m) ∧ Odd t)
    (h_anti : StrictAnti ς)
    (h_far : ∀ q, if q < a then (t : ℤ) / 2 < ς q - O.weight τ
      else ς q - O.weight τ < -((t : ℤ) / 2))
    (h_columns : O.colsPlus τ = positiveColumnCounts ς ((t : ℤ) / 2 + O.weight τ) ∧
      O.colsMinus τ = negativeColumnCounts ς (O.weight τ - (t : ℤ) / 2) (card m))
    {p : ℕ} (hp : p < card n) :
    hcParameter O.columnCount O.detExp (card n) τ p =
      doubledHCParameterWithInsertedBlock (card m) a t (O.weight τ) ς p := by
  let L := doubledHCParameterWithInsertedBlock (card m) a t (O.weight τ) ς
  obtain ⟨h_card, ha, h_odd⟩ := h_rank
  have h_step (q : ℕ) (hq : q + 1 < card n) : L q = L (q + 1) + 2 * O.columnCount τ (q + 1) + 2 :=
    O.doubledHCParameterWithInsertedBlock_step τ a t ς h_card ha h_odd h_anti h_far
      h_columns.1 h_columns.2 hq
  rw [mem_Ioc] at ha
  have ht : 0 < t := h_odd.pos
  have h_twice : 2 * ((t : ℤ) / 2) = (t : ℤ) - 1 := by
    have h_parity : t % 2 = 1 := Nat.odd_iff.1 h_odd
    omega
  have ha' : a < card n := by omega
  obtain ⟨h_plus, h_minus⟩ := O.columnCounts_vanish_outside_insertedBlock τ a t ς h_card ha.1
    h_far h_columns
  -- At height a the reflected negative columns cancel the determinant exponent.
  have h_agree : L a = hcParameter O.columnCount O.detExp (card n) τ a := by
    have hL : L a = (card m : ℤ) - 2 * a + 2 * ((t : ℤ) / 2) := by
      simp [L, doubledHCParameterWithInsertedBlock, ht]
    rw [hL, hcParameter, diagramWeight_apply,
      O.sum_columnCount_Ioo_eq_sum_colsMinus τ a
        (fun i hi ↦ h_plus (mem_Ioo.1 hi).1) (fun _ _ hi ↦ h_minus (by omega)),
      DescentPair.detExp]
    omega
  exact hcParameter_eq_of_steps τ L h_step ha' h_agree p hp

/-- After removing the constant offset in the doubled Harish-Chandra parameter, the entries are
those of the doubled stem `2 * ς` with a block of length `t` centred at `O.weight τ`
inserted after the first `a` entries. -/
lemma shiftedHCParameter_eq_insertBlockEntry
    [WeilData E] [DecidableEq n] (O : DescentPair E m n) (τ : InfinitePlace E) (a t : ℕ) (ς : ℕ → ℤ)
    (h_rank : card n = card m + t ∧ a ∈ Ioc 0 (card m) ∧ Odd t)
    (h_anti : StrictAnti ς)
    (h_far : ∀ q, if q < a then (t : ℤ) / 2 < ς q - O.weight τ
      else ς q - O.weight τ < -((t : ℤ) / 2))
    (h_columns : O.colsPlus τ = positiveColumnCounts ς ((t : ℤ) / 2 + O.weight τ) ∧
      O.colsMinus τ = negativeColumnCounts ς (O.weight τ - (t : ℤ) / 2) (card m))
    {p : ℕ} (hp : p < card n) :
    hcParameter O.columnCount O.detExp (card n) τ p -
      ((card m : ℤ) - 2 * a - 2 * O.weight τ) =
        if p < a then 2 * ς p
        else if p < a + t then 2 * O.weight τ + t - 1 - 2 * (p - a : ℕ)
        else 2 * ς (p - t) := by
  rw [O.hcParameter_eq_doubledHCParameterWithInsertedBlock τ a t ς h_rank h_anti h_far h_columns hp]
  exact doubledHCParameterWithInsertedBlock_sub_offset (card m) a t (O.weight τ) ς p h_rank.2.2

/-- If the only centre is down, has the weight of the descent character, and separates the two
signs of the stem, the doubled stem parameter has the entries and signs for the empty set of blocks. -/
lemma hasBlockEntriesAndSigns_stem
    {ι : Type} [DecidableEq ι] (O : DescentPair E m n) (τ : InfinitePlace E)
    (number : m ≃ Fin (card m)) (a : ℕ) (ς : ℕ → ℤ) (X : CentreSystem ι) (c : ι)
    (h_centre : X.centres = {c} ∧ X.isUp c = false ∧ X.centre c = O.weight τ)
    (h_stem : X.stem = (range (card m)).image fun p ↦ 2 * ς p)
    (h_order : StrictAnti ς ∧
      (∀ x, O.signs x = if number x < a then 1 else -1) ∧
      ∀ p, if p < a then O.weight τ < ς p else ς p < O.weight τ) :
    X.HasBlockEntriesAndSigns ∅ 1 (toHCParam O.signs (paramWAt number ς)) := by
  obtain ⟨h_single, h_down, h_value⟩ := h_centre
  obtain ⟨h_anti, h_signs, h_far⟩ := h_order
  have h_inj : Function.Injective (fun p ↦ 2 * ς p) :=
    fun _ _ h ↦ h_anti.injective (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
  have h_lowering : X.lowering ∅ = 0 := by simp [CentreSystem.lowering]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · simp [CentreSystem.rank, h_stem, card_image_of_injective _ h_inj]
  · rw [h_lowering]
    ext y
    simp [CentreSystem.entries, h_stem, paramWAt, number.exists_congr_left, Fin.exists_iff]
  · have h_beyond : X.IsBeyondOrientedCentre c (paramWAt number ς x) ↔ a ≤ number x := by
      have h := h_far (number x)
      rw [CentreSystem.IsBeyondOrientedCentre, h_down, h_value, ite_eq_right Bool.false_ne_true,
        paramWAt]
      split_ifs at h <;> omega
    have hc : c ∈ X.centres := by simp [h_single]
    have h_insert (y : ℤ) : X.sign (insert c ∅) y = 1 := by
      simp [CentreSystem.sign, h_single]
    rw [h_lowering, add_zero, one_mul,
      CentreSystem.sign_eq_ite_sign_insert hc (notMem_empty _), h_insert, h_signs]
    by_cases hx : (number x : ℕ) < a
    · rw [ite_eq_left hx, ite_eq_right (fun h ↦ (h_beyond.1 h).not_gt hx)]
    · rw [ite_eq_right hx, ite_eq_left (h_beyond.2 (Nat.le_of_not_gt hx))]

/-- The shifted target parameter of a descent pair with one block inserted has the entries
and signs of the stem together with that block. -/
lemma hasBlockEntriesAndSigns_insertedBlock
    {ι : Type} [DecidableEq ι] [WeilData E] [DecidableEq n]
    (O : DescentPair E m n) (τ : InfinitePlace E)
    (a : ℕ) (ς : ℕ → ℤ) (X : CentreSystem ι) (c : ι) (u : ℤ)
    (h_centre : X.centres = {c} ∧ X.centre c = O.weight τ)
    (h_stem : X.stem = (range (card m)).image (fun p ↦ 2 * ς p) ∧
      StrictAnti ς ∧ Odd (card m))
    (h_parameters : card n = card m + X.length c ∧ a ≤ card m ∧
      ∀ p < card n, hcParameter O.columnCount O.detExp (card n) τ p - 2 * u + 1 =
        if p < a then 2 * ς p
        else if p < a + X.length c then 2 * O.weight τ + X.length c - 1 - 2 * (p - a : ℕ)
        else 2 * ς (p - X.length c)) :
    X.HasBlockEntriesAndSigns (insert c ∅) 1 (toHCParam 1 fun x : n ↦ O.paramV τ x - 2 * u) := by
  obtain ⟨h_single, h_value⟩ := h_centre
  obtain ⟨h_stem, h_anti, h_odd⟩ := h_stem
  obtain ⟨h_card, ha, h_entry⟩ := h_parameters
  have h_inj : Function.Injective (fun p ↦ 2 * ς p) :=
    fun _ _ h ↦ h_anti.injective (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
  have h_stem_card : #X.stem = card m := by
    rw [h_stem, card_image_of_injective _ h_inj, Finset.card_range]
  have h_lowering : X.lowering (insert c ∅) = 1 := by
    simp [CentreSystem.lowering, h_stem_card, h_odd]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · simp [CentreSystem.rank, h_stem_card, h_card]
  · let shift (y : ℤ) := y - 2 * u + 1
    have h_image : univ.image (shift ∘ O.paramV τ) =
        (range (card n)).image
          (shift ∘ hcParameter O.columnCount O.detExp (card n) τ) := by
      rw [← image_image, ← image_image, O.isHCParam_paramV.image_eq τ]
    rw [h_lowering, CentreSystem.entries_insert, CentreSystem.block, h_value]
    refine h_image.trans (Finset.ext fun y ↦ ?_)
    simp only [CentreSystem.entries, biUnion_empty, union_empty, h_stem, mem_union, mem_image,
      Finset.mem_range, mem_centredBlock, Function.comp_apply, shift]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [h_entry p hp]
      split_ifs
      · exact .inl ⟨p, by omega, rfl⟩
      · exact .inr ⟨p - a, by omega, rfl⟩
      · exact .inl ⟨p - X.length c, by omega, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨b, hb, rfl⟩)
      · -- A stem entry is either before the block or moves by its whole length.
        by_cases h_above : p < a
        · exact ⟨p, by omega, by rw [h_entry p (by omega), ite_eq_left h_above]⟩
        · refine ⟨p + X.length c, by omega, ?_⟩
          rw [h_entry (p + X.length c) (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), Nat.add_sub_cancel]
      · refine ⟨a + b, by omega, ?_⟩
        rw [h_entry (a + b) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          Nat.add_sub_cancel_left]
  · simp [CentreSystem.sign, h_single]

/-- An interval of positive signs of length `a` leaves `card m - a` negative signs. -/
lemma negCount_signs_of_interval (O : DescentPair E m n) (number : m ≃ Fin (card m)) (a : ℕ)
    (h_signs : ∀ x, O.signs x = if (number x : ℕ) < a then 1 else -1) :
    negCount O.signs = card m - a := by
  rw [negCount, Fintype.card_subtype]
  exact card_filter_of_equiv_fin_mem_Ico number a (card m) (fun x ↦ by
    simp [h_signs, mem_Ico, (number x).isLt, units_ne_neg_self]) le_rfl

/-- Inserting a single, separated down block with the descent character's weight gives
the block rule for the two doubled parameters. -/
lemma isBlockRule_paramV_of_downCentre
    {ι : Type} [DecidableEq ι] [WeilData E] [DecidableEq n] (O : DescentPair E m n)
    (τ : InfinitePlace E) (number : m ≃ Fin (card m)) (a : ℕ) (ς : ℕ → ℤ)
    (C : CentreSystem ι) (c : ι) (h : ℕ)
    (h_single : C.centres = {c}) (h_down : C.isUp c = false) (h_value : C.centre c = O.weight τ)
    (h_stem : C.stem = (range (card m)).image fun p ↦ 2 * ς p)
    (h_signs : ∀ x, O.signs x = if (number x : ℕ) < a then 1 else -1)
    (h_order : StrictAnti ς) (h_cut : a ∈ Ioc 0 (card m))
    (h_card : card n = card m + C.length c)
    (h_odd : Odd (card m)) (h_length_odd : Odd (C.length c))
    (h_side : ∀ q, if q < a then (C.length c : ℤ) / 2 < ς q - O.weight τ
      else ς q - O.weight τ < -((C.length c : ℤ) / 2))
    (h_columns : O.colsPlus τ = positiveColumnCounts ς ((C.length c : ℤ) / 2 + O.weight τ) ∧
      O.colsMinus τ = negativeColumnCounts ς (O.weight τ - (C.length c : ℤ) / 2) (card m))
    (h_separated : C.IsSeparated h)
    (h_gap : gapThreshold (m ⊕ n) 0 ≤ h) :
    IsBlockRule (negCount O.signs : ℤ) ((card n / 2 : ℕ) + O.weight τ)
      (toHCParam O.signs (paramWAt number ς)) (toHCParam 1 (O.paramV τ)) := by
  let u : ℤ := (negCount O.signs : ℤ) - O.weight τ - (card m / 2 : ℕ)
  have h_away (p : ℕ) : if p < a then O.weight τ < ς p else ς p < O.weight τ := by
    have h_p := h_side p
    split_ifs at h_p ⊢ <;> omega
  have h_initial := O.hasBlockEntriesAndSigns_stem τ number a ς C c ⟨h_single, h_down, h_value⟩
    h_stem ⟨h_order, h_signs, h_away⟩
  have h_offset : (card m : ℤ) - 2 * a - 2 * O.weight τ = 2 * u - 1 := by
    have h_minus := O.negCount_signs_of_interval number a h_signs
    have ha := (mem_Ioc.1 h_cut).2
    have h_mod := Nat.odd_iff.1 h_odd
    dsimp [u]
    omega
  have h_target := O.hasBlockEntriesAndSigns_insertedBlock τ a ς C c u
    ⟨h_single, h_value⟩ ⟨h_stem, h_order, h_odd⟩
    ⟨h_card, (mem_Ioc.1 h_cut).2, fun p hp ↦ by
      have h_entry := O.shiftedHCParameter_eq_insertBlockEntry τ a (C.length c) ς
        ⟨h_card, h_cut, h_length_odd⟩ h_order h_side h_columns hp
      rw [h_offset] at h_entry
      rw [← h_entry]
      omega⟩
  have h_mem : c ∈ C.centres := by
    rw [h_single]
    exact mem_singleton_self _
  have h_rule := h_initial.isBlockRule_insert_of_down h_target rfl h_separated
    (empty_subset _) h_mem (notMem_empty _)
    (by simpa only [gapThreshold, Fintype.card_sum, Nat.add_zero] using h_gap) h_down
  rw [h_value] at h_rule
  have h_base : (negCount O.signs : ℤ) = O.weight τ + (card m / 2 : ℕ) + u := by
    dsimp [u]
    omega
  rw [h_base]
  simpa [add_comm] using h_rule.shift u 0

/-- For a decreasing doubled stem and one down block, the interval numbering orders each
sign correctly and the column formulas vanish above the corresponding sign counts. -/
lemma fitsParams_of_intervalNumbering
    (O : DescentPair E m n) (number : m ≃ Fin (card m)) (a : ℕ)
    (ς : InfinitePlace E → ℕ → ℤ) (t : InfinitePlace E → ℕ)
    (h_signs : ∀ x, O.signs x = if (number x : ℕ) < a then 1 else -1)
    (h_numbering : ∀ x, O.numbering x =
      if (number x : ℕ) < a then (number x : ℕ) else card m - 1 - number x)
    (h_order : ∀ τ, StrictAnti (ς τ)) (ha : a ≤ card m)
    (h_side : ∀ τ q, if q < a then (t τ : ℤ) / 2 < ς τ q - O.weight τ
      else ς τ q - O.weight τ < -((t τ : ℤ) / 2))
    (h_columns : ∀ τ, O.colsPlus τ = positiveColumnCounts (ς τ) ((t τ : ℤ) / 2 + O.weight τ) ∧
      O.colsMinus τ = negativeColumnCounts (ς τ) (O.weight τ - (t τ : ℤ) / 2) (card m))
    (h_corresponds : ParamsCorrespond (fun _ ↦ negCount O.signs)
      ((card n / 2 : ℕ) + O.weight ·) (fun τ ↦ paramWAt number (ς τ)) O.paramV O.signs 1) :
    O.FitsParams (fun τ ↦ paramWAt number (ς τ)) := by
  refine ⟨h_corresponds, fun τ x ↦ ?_, fun τ i hi ↦ ?_, fun τ i hi ↦ ?_⟩
  · by_cases hx : (number x : ℕ) < a
    · have h_count : #{y : m | (number y : ℕ) < a ∧ number y < number x} = number x :=
        card_filter_of_equiv_fin_mem_Ico number 0 (number x) (fun y ↦ by
          simp only [mem_Ico, Nat.zero_le, true_and, Fin.lt_def]
          exact ⟨And.right, fun hy ↦ ⟨hy.trans hx, hy⟩⟩) (number x).isLt.le
      simpa [h_numbering, h_signs, hx, paramWAt_lt_iff number (h_order τ)] using h_count.symm
    · have h_count : #{y : m | a ≤ (number y : ℕ) ∧ number x < number y} =
          card m - (number x + 1) :=
        card_filter_of_equiv_fin_mem_Ico number _ _ (fun y ↦ by
          simp only [mem_Ico, Nat.succ_le_iff, Fin.lt_def]
          exact ⟨fun hy ↦ ⟨hy.2, (number y).isLt⟩,
            fun hy ↦ ⟨(Nat.le_of_not_gt hx).trans hy.1.le, hy.1⟩⟩) le_rfl
      simpa [h_numbering, h_signs, hx, paramWAt_lt_iff number (h_order τ), tsub_tsub,
        add_comm] using h_count.symm
  · have h_plus : Fintype.card {x // O.signs x = 1} = a := by
      rw [Fintype.card_subtype, ← Nat.sub_zero a]
      exact card_filter_of_equiv_fin_mem_Ico number 0 a (fun x ↦ by
        simp [h_signs]) ha
    rw [congrFun (h_columns τ).1 i, positiveColumnCounts_apply, Int.toNat_eq_zero]
    have h_far := h_side τ (i - 1)
    rw [ite_eq_right (by omega)] at h_far
    have h_max : (t τ : ℤ) / 2 + O.weight τ ≤ ς τ i ⊔ ((t τ : ℤ) / 2 + O.weight τ) :=
      le_sup_right
    omega
  · have h_minus := O.negCount_signs_of_interval number a h_signs
    rw [congrFun (h_columns τ).2 i, negativeColumnCounts_apply, Int.toNat_eq_zero]
    by_cases h_height : i ≤ card m
    · have h_far := h_side τ (card m - i)
      rw [ite_eq_left (by omega)] at h_far
      have h_min : ς τ (card m - i - 1) ⊓ (O.weight τ - (t τ : ℤ) / 2) ≤
          O.weight τ - (t τ : ℤ) / 2 := inf_le_right
      omega
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h_height), Nat.zero_sub]
      have h_min : ς τ 0 ⊓ (O.weight τ - (t τ : ℤ) / 2) ≤ ς τ 0 := inf_le_left
      omega

/-- A separated descent centre gives the correspondence of the doubled parameters.
The signs and the numbering within each sign are determined by the cut `a`. -/
lemma fitsParams_of_descentCentres
    [WeilData E] [DecidableEq n] (O : DescentPair E m n) (number : m ≃ Fin (card m))
    (a t j gap : ℕ) (ς : InfinitePlace E → ℕ → ℤ) (weight : InfinitePlace E → ℕ → ℕ)
    (hj : 1 ≤ j) (h_cut : a ∈ Ioc 0 (card m)) (h_card : card n = card m + t)
    (h_odd : Odd (card m)) (ht : Odd t) (h_gap : gapThreshold (m ⊕ n) 0 ≤ gap)
    (h_signs : ∀ x, O.signs x = if (number x : ℕ) < a then 1 else -1)
    (h_numbering : ∀ x, O.numbering x =
      if O.signs x = 1 then (number x : ℕ) else card m - 1 - number x)
    (h_order : ∀ τ, StrictAnti (ς τ))
    (h_weight : ∀ τ, O.weight τ = -(weight τ j : ℤ))
    (h_side : ∀ τ q, if q < a then (t : ℤ) / 2 < ς τ q - O.weight τ
      else ς τ q - O.weight τ < -((t : ℤ) / 2))
    (h_columns : ∀ τ, O.colsPlus τ = positiveColumnCounts (ς τ) ((t : ℤ) / 2 + O.weight τ) ∧
      O.colsMinus τ = negativeColumnCounts (ς τ) (O.weight τ - (t : ℤ) / 2) (card m))
    (h_separated : ∀ τ, (descentCentresAt (card m) t j (ς τ) (weight τ)).IsSeparated gap) :
    O.FitsParams (fun τ ↦ paramWAt number (ς τ)) := by
  have h_number (x : m) : O.numbering x =
      if (number x : ℕ) < a then (number x : ℕ) else card m - 1 - number x := by
    rw [h_numbering, h_signs]
    by_cases hx : (number x : ℕ) < a
    · simp only [ite_eq_left hx, ite_true]
    · have h_ne : (-1 : ℤˣ) ≠ 1 := (units_ne_neg_self 1).symm
      simp only [ite_eq_right hx, ite_eq_right h_ne]
  refine O.fitsParams_of_intervalNumbering number a ς (fun _ ↦ t) h_signs h_number
    h_order (mem_Ioc.1 h_cut).2 h_side h_columns ?_
  intro τ
  let C := descentCentresAt (card m) t j (ς τ) (weight τ)
  let c : ℕ ⊕ ℕ := .inr (j - 1)
  have h_length : C.length c = t := by simp [C, c, descentCentresAt, gridCentresOn]
  exact O.isBlockRule_paramV_of_downCentre τ number a (ς τ) C c gap rfl rfl
    ((descentCentresAt_centre _ _ _ _ _ hj).trans (h_weight τ).symm)
    (by simp [C, descentCentresAt, gridCentresOn]) h_signs (h_order τ) h_cut
    (by simpa only [h_length] using h_card) h_odd (by simpa only [h_length] using ht)
    (by simpa only [h_length] using h_side τ) (by simpa only [h_length] using h_columns τ)
    (h_separated τ) h_gap

/-- A strictly wider gap about a centre gives the two strict bounds at the cut. -/
lemma sub_weight_bounds_of_gap {a q gap t : ℕ} {s w : ℤ}
    (h_length : (t : ℤ) / 2 < gap)
    (h_gap : if q < a then (gap : ℤ) ≤ s - w else s - w ≤ -(gap : ℤ)) :
    if q < a then (t : ℤ) / 2 < s - w else s - w < -((t : ℤ) / 2) := by
  split_ifs at h_gap ⊢ <;> omega

end ThetaLift.DescentPair

end
