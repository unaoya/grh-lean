module

public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge -- shake: keep

/-!
# Weights of regular parameters and bounds on boxes

A weight is a pair `(κ, e)`: `κ w h` is the number of columns of height `h` at the place `w`, and
`e w` is the power of the determinant. `DiscreteSeries.IsHCParam κ e l` says that `l w` lists twice the
Harish-Chandra parameter of `(κ, e)` in some order. This file finds a weight for each regular
parameter `l = 2λ` (`DiscreteSeries.HCParam.HasGap`). It also bounds a weight by its parameter: the number of
boxes and the power of the determinant.

## Main definitions and results

* `DiscreteSeries.Exchange.boxes_le_card_mul_of_isHCParam`, `DiscreteSeries.Exchange.natAbs_le_of_isHCParam`: a bound `β`
  on the entries of `l` bounds the number of boxes and, for nonempty `n`, the determinant power.
* `DiscreteSeries.Exchange.weightsOfRegularParameter_spec`: every regular parameter comes from a weight;
  `DiscreteSeries.Exchange.columnsFromHalves_spec` adds control of the determinant power from below.

Notions from other files:
* `ThetaFunction.boxes κ N`: the number of boxes in the columns of height below `N`, over all places.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

section WeightsOfParameters

open Finset Fintype

namespace DiscreteSeries.Exchange
open Analysis.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

variable {Φ n : Type} [Fintype Φ] [Fintype n]

/-- If `l` is twice the Harish-Chandra parameter of the weight `(κ, e)` and `|l w i| ≤ β` for all
`i`, then `|hcParameter κ e (card n) w p| ≤ β` at every position `p < card n`. Here
`hcParameter κ e N w p` is the entry at the position `p`, counted from `0`, of twice the
Harish-Chandra parameter of `(κ, e)` at `w` in rank `N`. -/
lemma abs_hcParameter_le_of_isHCParam {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} {w : Φ} (hβ : ∀ i : n, |l w i| ≤ β) {p : ℕ}
    (hp : p < Fintype.card n) : |hcParameter κ e (Fintype.card n) w p| ≤ β := by
  classical
  refine (Fintype.truncEquivFin n).induction_on fun order ↦ ?_
  let q : Fin (Fintype.card n) := ⟨p, hp⟩
  let i := decreasingPositionIndex (hl.injective w) order.symm q
  have hi : l w i = hcParameter κ e (Fintype.card n) w p :=
    (hl.decreasingPositionIndex_spec w order.symm q).2.1
  simpa [← hi] using hβ i

/-- Let `hcParameter κ e N w p` be the entry at the position `p`, counted from `0`, of twice the
Harish-Chandra parameter of the weight `(κ, e)` at `w` in rank `N`. For `0 < N` its last entry, at
the position `N - 1`, is `2 e w + 1 - N`. -/
lemma hcParameter_sub_one (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) {N : ℕ} (hN : 0 < N) (w : Φ) :
    hcParameter κ e N w (N - 1) = 2 * e w + 1 - N := by
  have h_empty : Ioo (N - 1) N = ∅ := by grind
  rw [hcParameter, diagramWeight_apply, h_empty, Finset.sum_empty]
  omega

/-- If `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)` (`IsHCParam`), where
`κ w h` is the number of columns of height `h` at the place `w : Φ`, and `|l w i| ≤ β` for all `w`
and `i`, then `κ` has at most `card Φ * card n * β` boxes in columns of height below `card n`. -/
lemma boxes_le_card_mul_of_isHCParam {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} (hβ : ∀ (w : Φ) (i : n), |l w i| ≤ β) :
    boxes κ (Fintype.card n) ≤ Fintype.card Φ * Fintype.card n * β := by
  classical
  -- The boxes are counted by rows. A row length is at most half the difference between an entry
  -- of `l w` and the smallest entry `2 e w + 1 - card n`, so at most `β`.
  have h_row (w : Φ) (i : Fin (card n)) : diagramWeight (rankAt fun _ ↦ n) κ (w, i) ≤ β := by
    have h_entry :
        |2 * (e w + diagramWeight (rankAt fun _ ↦ n) κ (w, i)) + card n - 1 - 2 * (i : ℕ)| ≤ β :=
      abs_hcParameter_le_of_isHCParam hl (hβ w) i.isLt
    have h_last : |2 * e w + 1 - card n| ≤ β := by
      simpa [hcParameter_sub_one κ e i.pos w] using
        abs_hcParameter_le_of_isHCParam hl (hβ w) (Nat.sub_one_lt_of_lt i.isLt)
    grind [abs_le]
  calc boxes κ (card n)
      = ∑ x : Φ × Fin (card n), diagramWeight (rankAt fun _ ↦ n) κ (x.1, x.2) :=
        FitsRanks.refl.sum_diagramWeight_eq_boxes.symm
    _ ≤ ∑ _x : Φ × Fin (card n), β := sum_le_sum fun x _ ↦ h_row x.1 x.2
    _ = card Φ * card n * β := by simp

/-- Let `n` be nonempty. If `l` is twice the Harish-Chandra parameter of the weight `(κ, e)` and
`|l w i| ≤ β` for all `i`, then the power of the determinant at `w` satisfies `|e w| ≤ β`. -/
lemma natAbs_le_of_isHCParam [Nonempty n] {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} {w : Φ} (hβ : ∀ i : n, |l w i| ≤ β) : (e w).natAbs ≤ β := by
  -- The largest entry of `l w` is at least `2 e w + card n - 1`, and the smallest is
  -- `2 e w + 1 - card n`.
  have h_first :
      |2 * (e w + diagramWeight (fun _ ↦ card n) κ (w, 0)) + card n - 1 - 2 * (0 : ℕ)| ≤ β :=
    abs_hcParameter_le_of_isHCParam hl hβ card_pos
  have h_last : |2 * e w + 1 - card n| ≤ β := by
    simpa [hcParameter_sub_one κ e card_pos w] using
      abs_hcParameter_le_of_isHCParam hl hβ (Nat.sub_one_lt card_ne_zero)
  grind [abs_le, Fintype.card_pos (α := n)]

/-- Compute column multiplicities from the increasing list of parameter entries. The recursion records the bottom gap at the current height and continues on the remaining entries. -/
def columnGaps : List ℤ → ℤ → (ℕ → ℕ) → ℕ → ℕ
  | [], _, f => f
  | x :: xs, g, f => columnGaps xs (x + 1) (Function.update f (xs.length + 1) (x - g).toNat)

/-- Record the gap from `g` to the first entry `x` at height `xs.length + 1`. -/
lemma columnGaps_cons (x : ℤ) (xs : List ℤ) (g : ℤ) (f : ℕ → ℕ) :
    columnGaps (x :: xs) g f =
      columnGaps xs (x + 1) (Function.update f (xs.length + 1) (x - g).toNat) := rfl

/-- The gaps between successive sorted entries determine the new column multiplicities, while
columns above the number of entries retain their prescribed multiplicities. -/
lemma columnGaps_spec {ι : Type} {v : ι → ℤ} (hv : v.Injective) (S : Finset ι)
    (g : ℤ) (f : ℕ → ℕ) (hg : ∀ i ∈ S, g ≤ v i) :
    let κ := columnGaps ((S.map ⟨v, hv⟩).sort) g f
    (∀ k > #S, κ k = f k) ∧
      ∀ i ∈ S, ∃ p < #S, v i + p + 1 = g + (#S + ∑ k ∈ Ioc p #S, κ k : ℕ) := by
  classical
  induction S using induction_on_min_value v generalizing g f with
  | empty => simp [columnGaps]
  | insert a S ha h_min ih =>
    have h_gap (i : ι) (hi : i ∈ S) : v a + 1 ≤ v i :=
      (h_min i hi).lt_of_ne (hv.ne (ne_of_mem_of_not_mem hi ha).symm)
    have h_le : g ≤ v a := hg a (mem_insert_self a S)
    let updated := Function.update f (#S + 1) (v a - g).toNat
    let κ := columnGaps ((S.map ⟨v, hv⟩).sort) (v a + 1) updated
    obtain ⟨h_high, h_position⟩ := ih (v a + 1) updated h_gap
    have h_new : (κ (#S + 1) : ℤ) = v a - g := by
      simp [κ, h_high, updated, Int.toNat_sub_of_le h_le]
    have h_sorted : (((insert a S).map ⟨v, hv⟩).sort) = v a :: ((S.map ⟨v, hv⟩).sort) := by
      rw [Finset.map_insert]
      apply Finset.sort_insert
      · simpa using h_min
      · simpa using ha
    simp only [h_sorted, columnGaps_cons, length_sort, card_map, card_insert_of_notMem ha,
      forall_mem_insert]
    refine ⟨fun k hk ↦ ?_, ⟨#S, Nat.lt_succ_self _, ?_⟩, fun i hi ↦ ?_⟩
    · exact (h_high k (by omega)).trans (Function.update_of_ne hk.ne' _ _)
    · simp only [κ, updated] at h_new
      simp
      omega
    · obtain ⟨p, hp_lt, hp_eq⟩ := h_position i hi
      refine ⟨p, by omega, ?_⟩
      grind [sum_Ioc_succ_top]

/-- Compute column multiplicities from the sorted half-entries of a Harish-Chandra parameter,
keeping the prescribed multiplicities above the rank. -/
def columnsFromHalves (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (l : Φ → n → ℤ) (w : Φ) : ℕ → ℕ :=
  columnGaps ((univ.image (fun i ↦ l w i / 2)).sort) (e w - Fintype.card n / 2) (κ w)

/-- The sorted half-entries give a weight of the required parameter. -/
lemma columnsFromHalves_spec {s : n → ℤˣ} (κ : Φ → ℕ → ℕ) {e : Φ → ℤ} {c : ℕ} {l : Φ → n → ℤ}
    (hc : ∀ w : Φ, (toHCParam s (l w)).HasGap c)
    (he_le : ∀ (w : Φ) (i : n), e w ≤ l w i / 2 + Fintype.card n / 2) :
    IsHCParam (columnsFromHalves κ e l)
      (fun w ↦ e w + columnsFromHalves κ e l w (Fintype.card n)) l ∧
      ∀ w : Φ, ∀ k > Fintype.card n, columnsFromHalves κ e l w k = κ w k := by
  classical
  -- By parity `l w i` is determined by its half, so the halves are distinct; apply
  -- `columnGaps_spec` to them.
  have h_parity (w : Φ) (i : n) : (l w i + Fintype.card n - 1) % 2 = 0 :=
    Int.even_iff.1 ((hc w).parity i)
  have h_half (w : Φ) : Function.Injective fun i : n ↦ l w i / 2 := fun i j _ ↦
    (hc w).injective (by grind [h_parity w i, h_parity w j])
  let f := columnsFromHalves κ e l
  have h_gaps (w : Φ) : (∀ k > Fintype.card n, f w k = κ w k) ∧
      ∀ i : n, ∃ p < Fintype.card n, l w i / 2 + p + 1 = e w - Fintype.card n / 2 +
        (Fintype.card n + ∑ k ∈ Ioc p (Fintype.card n), f w k : ℕ) := by
    simpa [f, columnsFromHalves, Finset.map_eq_image] using
      columnGaps_spec (h_half w) univ (e w - Fintype.card n / 2) (κ w)
        fun i _ ↦ sub_le_iff_le_add.2 (he_le w i)
  refine ⟨fun w ↦ ⟨(hc w).injective, fun i ↦ ?_⟩, fun w ↦ (h_gaps w).1⟩
  obtain ⟨p, hp_lt, hp_eq⟩ := (h_gaps w).2 i
  refine ⟨p, hp_lt, ?_⟩
  have h_split : (Ioo p (Fintype.card n)).sum (f w) + f w (Fintype.card n) =
      ∑ k ∈ Ioc p (Fintype.card n), f w k := sum_Ioo_add_eq_sum_Ioc hp_lt
  rw [hcParameter, diagramWeight_apply]
  grind [h_parity w i]

/-- The minimum of `{0} ∪ {l w i / 2 + card n / 2 | i : n}`. This is the common cutoff used
to recover the column multiplicities and the determinant exponent at the place `w`. -/
noncomputable def regularParameterMinimum (l : Φ → n → ℤ) (w : Φ) : ℤ :=
  (insert 0 (univ.image fun i : n ↦ l w i / 2 + Fintype.card n / 2)).min' (insert_nonempty ..)

omit [Fintype Φ] in
/-- The regular parameter cutoff is at most each shifted half-entry. -/
lemma regularParameterMinimum_le_half_entry (l : Φ → n → ℤ) (w : Φ) (i : n) :
    regularParameterMinimum l w ≤ l w i / 2 + Fintype.card n / 2 := by
  classical
  exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

/-- The column multiplicities of the weight of a regular parameter. -/
noncomputable def regularParameterColumns (l : Φ → n → ℤ) : Φ → ℕ → ℕ :=
  columnsFromHalves 0 (regularParameterMinimum l) l

/-- The determinant exponent of the weight of a regular parameter. -/
noncomputable def regularParameterDetExp (l : Φ → n → ℤ) (w : Φ) : ℤ :=
  regularParameterMinimum l w + regularParameterColumns l w (card n)

/-- The columns and determinant exponent recover the regular parameter. -/
lemma weightsOfRegularParameter_spec {s : n → ℤˣ} {c : ℕ} {l : Φ → n → ℤ}
    (hc : ∀ w : Φ, (toHCParam s (l w)).HasGap c) :
    IsHCParam (regularParameterColumns l) (regularParameterDetExp l) l :=
  (columnsFromHalves_spec 0 hc (regularParameterMinimum_le_half_entry l)).1

end DiscreteSeries.Exchange

end WeightsOfParameters

end
