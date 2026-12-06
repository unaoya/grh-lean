module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import Representations.SchurModule.YoungDiagram.Weights.WeightParameters

/-! # Harish-Chandra parameters of the row forms

## Relation to the literature

Source: undetermined.
-/

open DiscreteSeries MatrixAlgebra SchurModule Weil

public section


namespace DiscreteSeries

open Finset Fintype Nat

/-- At the last node of the even row grid, the numbered entries and the vertical blocks
give the doubled Harish-Chandra parameter of the row diagram. -/
private lemma isHCParam_gridParamAt_of_doubledRowParameterAt
    {I Φ : Type} [Fintype I] [Fintype Φ] {k r t m : ℕ} (number : I ≃ Fin r)
    (target : Φ → ℕ → ℤ) (liftWeight : Φ → ℕ → ℕ)
    (κ : Φ → ℕ → ℕ) (e : Φ → ℤ)
    (hk : 0 < k) (hm : Even m) (hr : r + 1 = k + m)
    (h_inj : ∀ τ, (gridParamAt number t 0 false 0 m (target τ) (liftWeight τ)).Injective)
    (h_sorted : ∀ τ p, p < columnStageRank k t m - 1 →
      doubledRowParameterAt k t (target τ) (liftWeight τ) p =
        hcParameter κ e (columnStageRank k t m - 1) τ p) :
    IsHCParam κ e (fun τ ↦ gridParamAt number t 0 false 0 m (target τ) (liftWeight τ)) := by
  classical
  let n := columnStageRank k t
  have h_card : card (GridNodeIndex I t false 0 m) = n m - 1 := by
    have hI : card I = r := (Fintype.card_congr number).trans (Fintype.card_fin r)
    simp only [card_gridNodeIndex, hI, Bool.toNat_false, add_zero, zero_mul, Nat.sub_zero]
    simp only [n, columnStageRank, Nat.mul_add, Nat.mul_one]
    omega
  have h_n_pos (j : ℕ) : 0 < n j := columnStageRank_pos hk t j
  have h_rank (j : ℕ) (hj : j < m) : n j + (t + 1) ≤ n m := calc
    _ = n (j + 1) := (columnStageRank_succ k t j).symm
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right (t + 1) (Nat.succ_le_of_lt hj)) k
  have h_even : m % 2 = 0 := even_iff.1 hm
  intro τ
  refine ⟨h_inj τ, ?_⟩
  rw [h_card]
  suffices h_occurs : ∀ i : GridNodeIndex I t false 0 m,
      ∃ p < n m - 1, gridParamAt number t 0 false 0 m (target τ) (liftWeight τ) i =
        doubledRowParameterAt k t (target τ) (liftWeight τ) p by
    intro i
    obtain ⟨p, hp, he⟩ := h_occurs i
    exact ⟨p, hp, he.trans (h_sorted τ p hp)⟩
  refine (gridBlockEquivAt number t false 0 m).forall_congr_left.2 ?_
  rintro ((⟨y, hy⟩ | ⟨⟨-, ⟨⟩⟩, -⟩) | ⟨j, b⟩)
  · suffices h_row : ∃ p < n m - 1, 2 * target τ y =
        doubledRowParameterAt k t (target τ) (liftWeight τ) p by
      simpa [gridParamAt, gridParameterOnBlocks_false, h_even] using h_row
    simp only [Bool.toNat_false, Nat.add_zero] at hy
    by_cases h_head : y + 1 < k
    · refine ⟨y, ?_, (ite_eq_left h_head).symm⟩
      have h_low : k ≤ n m := le_columnStageRank k t m
      omega
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = k - 1 + j := Nat.exists_eq_add_of_le (by omega)
      have hj : j < m := by omega
      have h_index : n j - 1 + 1 - k = (t + 1) * j := by
        have := h_n_pos j
        simp only [n, columnStageRank] at *
        rw [mul_comm (t + 1)]
        omega
      have h_pos : 0 < n j := h_n_pos j
      have h_low : k ≤ n j := le_columnStageRank k t j
      have h_step : n j + (t + 1) ≤ n m := h_rank j hj
      have h_tail : ¬n j - 1 + 1 < k := by omega
      refine ⟨n j - 1, by omega, ?_⟩
      rw [doubledRowParameterAt, ite_eq_right h_tail, h_index, ite_eq_left (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ t.succ_pos]
  · have hb : (b : ℕ) < t := b.isLt
    have hj : (j : ℕ) < m := j.isLt
    refine ⟨n j + b, by have := h_rank j hj; omega, ?_⟩
    have h_index : n j + b + 1 - k = b + 1 + (t + 1) * j := by
      simp only [n, columnStageRank]
      rw [mul_comm (t + 1)]
      omega
    have h_tail : ¬n j + b + 1 < k := by
      have h_low : k ≤ n j := le_columnStageRank k t j
      omega
    have hb_mod : (b : ℕ) + 1 < t + 1 := Nat.succ_lt_succ hb
    have h_mod : ((b : ℕ) + 1 + (t + 1) * j) % (t + 1) = b + 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_mod]
    have h_div : ((b : ℕ) + 1 + (t + 1) * j) / (t + 1) = j := by
      rw [Nat.add_mul_div_left _ _ t.succ_pos, Nat.div_eq_of_lt hb_mod, zero_add]
    simp [gridParamAt, gridParameterOnBlocks_false, h_even, doubledRowParameterAt, h_tail,
      h_index, Nat.dvd_iff_mod_eq_zero, h_mod, h_div, twiceBlockEntry]
    ring

end DiscreteSeries

namespace MatrixAlgebra

open Finset

/-- A highest-weight entry and its doubled `ρ` shift determine the
corresponding entry of the doubled Harish–Chandra parameter. -/
private lemma hcParameter_eq_of_twice_weight_entry
    {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {e : Φ → ℤ}
    {n p : ℕ} {τ : Φ} {weight parameter : ℤ}
    (h_weight : weight = e τ + (∑ q ∈ Ioo p n, κ τ q : ℕ))
    (h_param : 2 * weight = parameter - twiceBlockEntry n p) :
    parameter = hcParameter κ e n τ p := by
  rw [h_weight, twiceBlockEntry] at h_param
  rw [hcParameter, diagramWeight_apply]
  linarith

end MatrixAlgebra

namespace DiscreteSeries

/-- At the last stage, the row grid has the Harish-Chandra parameter of the
branched column weight, with the determinant exponent of the last column stage. -/
lemma isHCParam_gridParamAt_lastRowStage
    {I Φ : Type} [Fintype I] [Fintype Φ] {k r t m halfGap : ℕ}
    (number : I ≃ Fin r) (h_rank : r + 1 = k + m) (hk : 1 < k) (hm : 0 < m)
    (h_m_even : Even m) (h_k_even : Even k) (h_r : Odd r) (h_t : Odd t)
    (h_gap : k + t + 1 ≤ halfGap) (weight long : Φ → ℕ)
    (h_weight : ∀ τ, 2 * (2 * halfGap) ≤ liftWeightAt (weight τ) halfGap 1) :
    let κ := branchingColumnCountsAt
      (columnCountsAt k t (2 * halfGap) (fun τ ↦ liftWeightAt (weight τ) halfGap 1) long)
      (keptColumnsAt k t halfGap)
    let e := fun τ ↦ lastWeightEntryAt m (columnStageRank k t (m - 1)) (liftWeightAt (weight τ) halfGap m)
    IsHCParam κ e (fun τ ↦ gridParamAt number t 0 false 0 m (targetParameterAt k (weight τ) halfGap)
      (liftWeightAt (weight τ) halfGap)) := by
  intro κ e
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  refine isHCParam_gridParamAt_of_doubledRowParameterAt number
    (fun τ ↦ targetParameterAt k (weight τ) halfGap) (fun τ ↦ liftWeightAt (weight τ) halfGap)
    κ e hk_pos h_m_even h_rank ?_ ?_
  · intro τ
    exact (hasGap_gridParamAt (z := false) (o := 0) (i := 0) (j := m)
      number hk_pos h_gap h_r h_t (h_weight τ)).injective
  · intro τ p hp
    exact MatrixAlgebra.hcParameter_eq_of_twice_weight_entry
      (highestWeightEntry_doubledRowParameterAt_eq_lastWeightEntryAt_add_sum
        hk hm h_k_even h_t h_gap (weight τ) (long τ) hp)
      (two_mul_highestWeightEntry_doubledRowParameterAt hk_pos h_k_even h_t h_gap
        (weight τ) (long τ) m p)

end DiscreteSeries

end
