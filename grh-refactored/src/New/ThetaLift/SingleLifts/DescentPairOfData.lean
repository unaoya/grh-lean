module

public import New.YoungDiagram.Grids.DescentCentres
public import New.YoungDiagram.Grids.GridCentres
public import New.YoungDiagram.Indices.IndexCounts
public import New.AutomorphicForm.FormSpaces.PrincipalForms -- shake: keep
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import New.YoungDiagram.Weights.Weights

/-!
# The descent pair of the row lift

The data of the row lift give the pair from `W_j` to the definite space
on the initial row basis extended by `Fin t`. The Harish-Chandra parameters of the two spaces
satisfy the correspondence for this pair.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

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
total number of columns above that height is the total number of negative columns. The former
name `sum_Ioo_posRank_columnCount_descentPair` used the standard cut `D.posRank j`. -/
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

/-- After removing the constant offset in the doubled Harish-Chandra parameter, the entries are
those of the doubled stem `2 * ς` with a block of length `t` centred at `O.weight τ`
inserted after the first `a` entries. The former names `hcParameter_descentPair` and
`shiftedHCParameter_descentPair_eq_insertBlockEntry` referred to the standard descent pair. -/
lemma shiftedHCParameter_eq_insertBlockEntry
    [WeilData E] [DecidableEq n] (O : DescentPair E m n) (τ : InfinitePlace E) (a t : ℕ) (ς : ℕ → ℤ)
    (h_rank : card n = card m + t ∧ a ∈ Ioc 0 (card m) ∧ Odd t)
    (h_anti : StrictAnti ς)
    (h_far : ∀ q, if q < a then (t : ℤ) / 2 < ς q - O.weight τ
      else ς q - O.weight τ < -((t : ℤ) / 2))
    (h_columns : ∀ i,
      O.colsPlus τ i = (ς (i - 1) - (ς i ⊔ ((t : ℤ) / 2 + O.weight τ)) - 1).toNat ∧
      O.colsMinus τ i =
        ((ς (card m - i - 1) ⊓ (O.weight τ - (t : ℤ) / 2)) - ς (card m - i) - 1).toNat)
    {p : ℕ} (hp : p < card n) :
    hcParameter O.columnCount O.detExp (card n) τ p -
      ((card m : ℤ) - 2 * a - 2 * O.weight τ) =
        if p < a then 2 * ς p
        else if p < a + t then 2 * O.weight τ + t - 1 - 2 * (p - a : ℕ)
        else 2 * ς (p - t) := by
  obtain ⟨h_card, ha, h_odd⟩ := h_rank
  rw [mem_Ioc] at ha
  let ℓ (p : ℕ) : ℤ :=
    if p < a then ς p - O.weight τ
    else if p < a + t then (t : ℤ) / 2 - (p - (a : ℤ))
    else ς (p - t) - O.weight τ
  let L (p : ℕ) : ℤ := (card m : ℤ) - 2 * a + 2 * ℓ p
  have ht : 0 < t := h_odd.pos
  have h_twice : 2 * ((t : ℤ) / 2) = (t : ℤ) - 1 := by
    have h_parity : t % 2 = 1 := Nat.odd_iff.1 h_odd
    omega
  have ha' : a < card n := by omega
  have h_plus {i : ℕ} (hi : a < i) : O.colsPlus τ i = 0 := by
    rw [(h_columns i).1, Int.toNat_eq_zero]
    have h_far_left := h_far (i - 1)
    rw [ite_eq_right (by omega)] at h_far_left
    have h_max : (t : ℤ) / 2 + O.weight τ ≤ ς i ⊔ ((t : ℤ) / 2 + O.weight τ) := le_sup_right
    omega
  have h_minus {i : ℕ} (hi : i < a + t) : O.colsMinus τ (card n - i) = 0 := by
    rw [(h_columns (card n - i)).2, Int.toNat_eq_zero]
    have h_far_right := h_far (card m - (card n - i))
    rw [ite_eq_left (by omega)] at h_far_right
    have h_min : ς (card m - (card n - i) - 1) ⊓ (O.weight τ - (t : ℤ) / 2) ≤
        O.weight τ - (t : ℤ) / 2 := inf_le_right
    omega
  have h_step (p : ℕ) (hp : p + 1 < card n) :
      L p = L (p + 1) + 2 * O.columnCount τ (p + 1) + 2 := by
    simp only [DescentPair.columnCount, mixedWeight]
    by_cases h_above : p < a
    · -- Above the block, the positive columns measure the step to the next entry or to the block.
      rw [h_minus (by omega), (h_columns (p + 1)).1, Nat.add_sub_cancel]
      have h_first := h_far p
      rw [ite_eq_left h_above] at h_first
      have h_next := h_far (p + 1)
      by_cases h_next_above : p + 1 < a
      · rw [ite_eq_left h_next_above] at h_next
        have h_order := h_anti p.lt_add_one
        simp only [L, ℓ, ite_eq_left h_above, ite_eq_left h_next_above, Nat.add_zero,
          max_eq_left (by omega : (t : ℤ) / 2 + O.weight τ ≤ ς (p + 1)),
          Int.toNat_of_nonneg (by omega : 0 ≤ ς p - ς (p + 1) - 1)]
        omega
      · rw [ite_eq_right h_next_above] at h_next
        simp only [L, ℓ, ite_eq_left h_above, ite_eq_right h_next_above,
          ite_eq_left (by omega : p + 1 < a + t), Nat.add_zero,
          max_eq_right (by omega : ς (p + 1) ≤ (t : ℤ) / 2 + O.weight τ),
          Int.toNat_of_nonneg (by omega : 0 ≤ ς p - ((t : ℤ) / 2 + O.weight τ) - 1)]
        omega
    -- The negative columns vanish within the block and measure the remaining steps below it.
    rw [h_plus (by omega), Nat.zero_add]
    by_cases h_next_inside : p + 1 < a + t
    · simp only [L, ℓ, ite_eq_right h_above, ite_eq_right (by omega : ¬p + 1 < a),
        ite_eq_left (by omega : p < a + t), ite_eq_left h_next_inside, h_minus h_next_inside]
      omega
    rw [(h_columns (card n - (p + 1))).2,
      (by omega : card m - (card n - (p + 1)) = p + 1 - t),
      (by omega : p + 1 - t - 1 = p - t)]
    have h_next := h_far (p + 1 - t)
    rw [ite_eq_right (by omega)] at h_next
    have h_first := h_far (p - t)
    by_cases h_inside : p < a + t
    · rw [ite_eq_left (by omega)] at h_first
      simp only [L, ℓ, ite_eq_right h_above, ite_eq_right (by omega : ¬p + 1 < a),
        ite_eq_left h_inside, ite_eq_right h_next_inside,
        min_eq_right (by omega : O.weight τ - (t : ℤ) / 2 ≤ ς (p - t)),
        Int.toNat_of_nonneg (by omega : 0 ≤ O.weight τ - (t : ℤ) / 2 - ς (p + 1 - t) - 1)]
      omega
    · rw [ite_eq_right (by omega)] at h_first
      have h_order : ς (p + 1 - t) < ς (p - t) := h_anti (by omega)
      simp only [L, ℓ, ite_eq_right h_above, ite_eq_right (by omega : ¬p + 1 < a),
        ite_eq_right h_inside, ite_eq_right h_next_inside,
        min_eq_left (by omega : ς (p - t) ≤ O.weight τ - (t : ℤ) / 2),
        Int.toNat_of_nonneg (by omega : 0 ≤ ς (p - t) - ς (p + 1 - t) - 1)]
      omega
  -- At height a the reflected negative columns cancel the determinant exponent.
  have h_agree : L a = hcParameter O.columnCount O.detExp (card n) τ a := by
    have hL : L a = (card m : ℤ) - 2 * a + 2 * ((t : ℤ) / 2) := by
      simp [L, ℓ, ht]
    rw [hL, hcParameter, diagramWeight_apply,
      O.sum_columnCount_Ioo_eq_sum_colsMinus τ a
        (fun i hi ↦ h_plus (mem_Ioo.1 hi).1) (fun _ _ hi ↦ h_minus (by omega)),
      DescentPair.detExp]
    omega
  rw [hcParameter_eq_of_steps τ L h_step ha' h_agree p hp]
  simp only [L, ℓ]
  split_ifs <;> omega

/-- If the only centre is down, has the weight of the descent character, and separates the two
signs of the stem, the doubled stem parameter has the entries and signs for the empty set of blocks.
The former name `hasBlockEntriesAndSigns_paramW` referred to the standard descent pair. -/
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
and signs of the stem together with that block. The former name
`hasBlockEntriesAndSigns_paramV` referred to the standard descent pair. -/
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
    rw [h_stem, card_image_of_injective _ h_inj, card_range]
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
    (h_columns : ∀ i,
      O.colsPlus τ i = (ς (i - 1) - (ς i ⊔ ((C.length c : ℤ) / 2 + O.weight τ)) - 1).toNat ∧
      O.colsMinus τ i =
        ((ς (card m - i - 1) ⊓ (O.weight τ - (C.length c : ℤ) / 2)) - ς (card m - i) - 1).toNat)
    (h_separated : C.IsSeparated h)
    (h_gap : 500 * (card m + card n) ^ 3 ≤ h) :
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
    (empty_subset _) h_mem (notMem_empty _) h_gap h_down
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
    (h_columns : ∀ τ i,
      O.colsPlus τ i = (ς τ (i - 1) - (ς τ i ⊔ ((t τ : ℤ) / 2 + O.weight τ)) - 1).toNat ∧
      O.colsMinus τ i = ((ς τ (card m - i - 1) ⊓ (O.weight τ - (t τ : ℤ) / 2)) -
        ς τ (card m - i) - 1).toNat)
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
    rw [(h_columns τ i).1, Int.toNat_eq_zero]
    have h_far := h_side τ (i - 1)
    rw [ite_eq_right (by omega)] at h_far
    have h_max : (t τ : ℤ) / 2 + O.weight τ ≤ ς τ i ⊔ ((t τ : ℤ) / 2 + O.weight τ) :=
      le_sup_right
    omega
  · have h_minus := O.negCount_signs_of_interval number a h_signs
    rw [(h_columns τ i).2, Int.toNat_eq_zero]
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
    (h_odd : Odd (card m)) (ht : Odd t) (h_gap : 500 * (card m + card n) ^ 3 ≤ gap)
    (h_signs : ∀ x, O.signs x = if (number x : ℕ) < a then 1 else -1)
    (h_numbering : ∀ x, O.numbering x =
      if O.signs x = 1 then (number x : ℕ) else card m - 1 - number x)
    (h_order : ∀ τ, StrictAnti (ς τ))
    (h_weight : ∀ τ, O.weight τ = -(weight τ j : ℤ))
    (h_side : ∀ τ q, if q < a then (t : ℤ) / 2 < ς τ q - O.weight τ
      else ς τ q - O.weight τ < -((t : ℤ) / 2))
    (h_columns : ∀ τ i,
      O.colsPlus τ i = (ς τ (i - 1) - (ς τ i ⊔ ((t : ℤ) / 2 + O.weight τ)) - 1).toNat ∧
      O.colsMinus τ i = ((ς τ (card m - i - 1) ⊓ (O.weight τ - (t : ℤ) / 2)) -
        ς τ (card m - i) - 1).toNat)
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

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P)

local notation "ιW" => RowBasisIndex (D.n 0) D.m
local notation "rowNumber" => Equiv.trans (rowBasisNumber (D.n 0) D.m) (finCongr D.card_rowIndex)

variable (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) {s : ιW → ℤˣ}
  (V : Space D.E ιW s) {w : FinPlace D.E}

/-- The j-th descent pair (`ThetaLift.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character
μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. The basis vectors of sign + are
numbered by `rowBasisNumber`, those of sign − in the reverse order. Let ς_τ denote the target
parameter `SchurModule.targetParameterAt`. The column count `colsPlus` at height i (the bound variable
`gap` below) is the positive part of ς_τ(i − 1) − max(ς_τ(i), (t − 1)/2 − w_j(τ)) − 1. The column
count `colsMinus` at height i is the positive part of
min(ς_τ(r − i − 1), −w_j(τ) − (t − 1)/2) − ς_τ(r − i) − 1. -/
def descentPair : DescentPair D.E ιW (ιW ⊕ Fin D.t) where
  toLevelPlaces := D.levelPlaces ϑ
  signs := D.signsW j
  W := signedSpace D.E (D.signsW j)
  incl := Function.Embedding.inl
  numbering c := if D.signsW j c = 1 then rowNumber c else D.r - 1 - rowNumber c
  colsPlus τ gap := (targetParameterAt D.k (D.weight τ) D.halfGap (gap - 1) -
    targetParameterAt D.k (D.weight τ) D.halfGap gap ⊔
    (D.t / 2 - D.liftWeight j τ) - 1).toNat
  colsMinus τ gap :=
      (targetParameterAt D.k (D.weight τ) D.halfGap (D.r - gap - 1) ⊓ (-D.liftWeight j τ - D.t / 2) -
        targetParameterAt D.k (D.weight τ) D.halfGap
        (D.r - gap) - 1).toNat
  u1Char := ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ j
  weight := (-D.liftWeight j ·)
  tamePart := ThetaLift.liftTamePart D.chiMLocal ϑ j
  hasWeight := by
    simpa only [← D.liftWeight_add 0, Nat.zero_add] using
      ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap ϑ j
  tame_eq_one _ hw := D.liftTamePart_eq_one_of_notMem_levelPlaces ϑ j hw
  rank_lt := by simp [D.t_odd.pos]

end New.Data

/-! ## Standard data -/

namespace New.Data

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

local notation "ιW" => RowBasisIndex (D.n 0) D.m
local notation "rowNumber" => Equiv.trans (rowBasisNumber (D.n 0) D.m) (finCongr D.card_rowIndex)

/-- The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is:
* it corresponds to the doubled parameter `paramV` on V_j, with weights `negCount (D.signsW j)`
  and ⌊(r + t)/2⌋ − w_j(τ);
* at every infinite place, `numbering c` is the position, counted from 0, of the basis vector c of
  W_j among those of its sign, ordered by decreasing ς for the sign + and increasing ς for −;
* `colsPlus τ i` vanishes if i exceeds the number of basis vectors of sign +, and `colsMinus τ i`
  vanishes if i exceeds the number of basis vectors of sign −.
The standard numbering and columns come from the cut at `D.posRank j`. -/
lemma fitsParams_descentPair
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : D.LiftIndex) :
    (D.descentPair ϑ j).FitsParams D.paramW := by
  let O := D.descentPair ϑ j
  let a := D.posRank j
  let number := Equiv.trans rowNumber (finCongr (D.card_rowIndex).symm)
  let ς (τ : D.Φ) := targetParameterAt D.k (D.weight τ) D.halfGap
  have h_param : (fun τ ↦ paramWAt number (ς τ)) = D.paramW := by
    funext τ x
    simp [paramWAt, paramW, D.basisNumber_eq_rowBasisNumber, number, ς]
  have h_signs (x : ιW) : O.signs x = if (number x : ℕ) < a then 1 else -1 := by
    simp [O, descentPair, signsW, signsWAt, D.basisNumber_eq_rowBasisNumber, number, a,
      posRank, positiveRankAt]
    split_ifs <;> first | rfl | omega
  have h_cut : a ∈ Ioc 0 (card ιW) := by
    dsimp [a]
    rw [mem_Ioc, card_rowIndex]
    grind [j.prop, D.r_add_one, D.k_pos]
  have h_weight (τ : D.Φ) : O.weight τ = -(D.liftWeight j τ : ℤ) := rfl
  have h_side (τ : D.Φ) (q : ℕ) :
      if q < a then (D.t : ℤ) / 2 < ς τ q - O.weight τ
      else ς τ q - O.weight τ < -((D.t : ℤ) / 2) := by
    apply DescentPair.sub_weight_bounds_of_gap (gap := D.halfGap)
    · have h_gap := D.k_add_t_add_one_le_halfGap
      omega
    · simpa only [h_weight, sub_neg_eq_add] using D.targetParameter_add_liftWeight_gap j τ q
  have h_columns (τ : D.Φ) (i : ℕ) :
      O.colsPlus τ i = (ς τ (i - 1) - (ς τ i ⊔ ((D.t : ℤ) / 2 + O.weight τ)) - 1).toNat ∧
      O.colsMinus τ i = ((ς τ (card ιW - i - 1) ⊓ (O.weight τ - (D.t : ℤ) / 2)) -
        ς τ (card ιW - i) - 1).toNat := by
    rw [card_rowIndex, h_weight]
    exact ⟨by simp only [O, descentPair, ς, sub_eq_add_neg], rfl⟩
  rw [← h_param]
  refine O.fitsParams_of_descentCentres number a D.t j (D.gap - D.t - 2) ς
    (fun τ l ↦ D.liftWeight l τ) j.prop.1 h_cut
    (by rw [card_rowIndex_sum_fin, card_rowIndex])
    (by simpa only [card_rowIndex] using D.r_odd) D.t_odd ?_ h_signs
    (fun x ↦ by
      have h_number : (number x : ℕ) = (rowNumber x : ℕ) := rfl
      rw [h_number]
      have h_formula : O.numbering x = if O.signs x = 1 then (rowNumber x : ℕ)
          else D.r - 1 - rowNumber x := rfl
      exact h_formula.trans (congrArg (fun r ↦
        if O.signs x = 1 then (rowNumber x : ℕ) else r - 1 - rowNumber x) D.card_rowIndex.symm)) D.targetParameter_strictAnti
    h_weight h_side h_columns ?_
  · have h_size : 500 * (D.r + (D.r + D.t)) ^ 3 + D.t + 2 ≤ D.gap :=
      D.nat_le_of_hasLogBound
    grind [card_rowIndex_sum_fin, card_rowIndex]
  · intro τ
    have h_centre : (.inr (j - 1) : ℕ ⊕ ℕ) ∈ (D.gridCentres τ false).centres := by
      simpa [gridCentres] using Nat.sub_one_lt_of_le j.prop.1 j.prop.2
    rw [card_rowIndex]
    exact (D.isSeparated_gridCentres τ false).subset (singleton_subset_iff.2 h_centre)

end New.Data

end
