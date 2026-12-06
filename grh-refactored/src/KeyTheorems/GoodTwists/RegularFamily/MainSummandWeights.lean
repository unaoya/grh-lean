module

public import AutomorphicTheory.ThetaLift.SingleLifts.ParamWOrdering
public import AutomorphicTheory.Weil.YoungDiagram.Grids.GridCentres
public import KeyTheorems.GoodTwists.LiftRepresentations.RowsFromEigensystems

/-! # Main-summand weights from a numbered Harish–Chandra parameter -/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields ThetaLift Weil

@[expose] public section


open Rows

namespace DiscreteSeries

/-- `2 * parameter v q = hcParameter d κ r v q` for a numbered parameter that
decreases strictly with the number. -/
lemma twice_param_eq_hcParameter_of_strictAnti
    {Φ I : Type} [Fintype Φ] [Fintype I] {r : ℕ}
    (number : I ≃ Fin r) {parameter : Φ → ℕ → ℤ} {d : Φ → ℕ → ℕ} {κ : Φ → ℤ}
    (hκ : IsHCParam d κ (fun v ↦ paramWAt number (parameter v)))
    (v : Φ) (h_anti : StrictAnti (parameter v)) (q : ℕ) (hq : q < r) :
    2 * parameter v q = hcParameter d κ r v q := by
  let i := number.symm ⟨q, hq⟩
  have h_number : (number i : ℕ) = q := by simp [i]
  have h_position := decreasingPosition_paramWAt number (parameter v) h_anti i
  have h_entry := hκ.eq_hcParameter v i
  rw [h_position, h_number, Fintype.card_congr number, Fintype.card_fin] at h_entry
  simpa only [paramWAt, h_number] using h_entry

end DiscreteSeries

namespace GoodTwists.Selmer

open Fintype

/-- The jumps of the form, after the shift by the descent weight and rank
difference, satisfy the main-summand window for a piecewise Harish–Chandra parameter. -/
lemma isMainSummandWeights_of_piecewiseHCParam
    {F : Type} [Field F] [CMType F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} {κ : Weight F}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {parameter : NumberField.InfinitePlace F → ℕ → ℤ} {j : ℕ}
    (h_card : card r = ranks.r) (h_diff : O.rankDiff = ranks.t) (h_odd : Odd ranks.t)
    (h_weight : ∀ v, O.weight v = -(weights.weight j v : ℤ))
    (h_diagram : ∀ v q, q < ranks.r → 2 * parameter v q =
      2 * (κ.2 v + ∑ i ∈ Finset.Ioo q ranks.r, (κ.1 v i : ℤ)) + ranks.r - 1 - 2 * q)
    (h_parameter : ∀ v q, parameter v q =
      if q + 1 < ranks.k then (ranks.k / 2 - 1 - q : ℤ)
      else weights.halfGap - weights.weight (q + 2 - ranks.k) v)
    (h_step : ∀ i v, weights.weight i v = weights.weight 0 v + i * (2 * weights.halfGap))
    (h_ranks : ranks.r + 1 = ranks.k + ranks.m) (h_gap : ranks.k + ranks.t + 1 ≤ weights.halfGap)
    (hkt : ranks.k ≤ ranks.t) (hk : 0 < ranks.k)
    (hj : j ∈ Set.Icc 1 ranks.m)
    (h_window : 2 * ranks.m * (2 * weights.halfGap) ≤ 2 * weights.halfGap ^ 2)
    (h_above : ∀ v, 2 * weights.halfGap ^ 2 + ranks.t < weights.weight j v) :
    IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight
      (card r) O.rankDiff fun σ : F →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)) := by
  have hkr : ranks.k ≤ ranks.r := by
    have := hj.1
    have := hj.2
    omega
  rw [h_card, h_diff]
  convert isMainSummandWeights_of_piecewiseParameter h_parameter h_step h_ranks h_gap hkt
    (hk.trans_le hkr) hk hkr hj h_window h_above using 1
  funext σ
  simp only [h_weight, mul_neg, sub_neg_eq_add]
  exact map_jumps_sub_eq_map_parameter h_odd parameter h_diagram σ _

/-- A numbering in decreasing order reads the piecewise Harish–Chandra
parameter from its diagram and gives the shifted weights of the main summand. -/
lemma isMainSummandWeights_of_numberedPiecewiseHCParam
    {F : Type} [Field F] [CMType F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} {κ : Weight F}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {parameter : NumberField.InfinitePlace F → ℕ → ℤ} {j : ℕ}
    (number : r ≃ Fin ranks.r)
    (hκ : IsHCParam κ.1 κ.2 (fun v ↦ paramWAt number (parameter v)))
    (h_anti : ∀ v, StrictAnti (parameter v))
    (h_diff : O.rankDiff = ranks.t) (h_odd : Odd ranks.t)
    (h_weight : ∀ v, O.weight v = -(weights.weight j v : ℤ))
    (h_parameter : ∀ v q, parameter v q =
      if q + 1 < ranks.k then (ranks.k / 2 - 1 - q : ℤ)
      else weights.halfGap - weights.weight (q + 2 - ranks.k) v)
    (h_step : ∀ i v, weights.weight i v = weights.weight 0 v + i * (2 * weights.halfGap))
    (h_ranks : ranks.r + 1 = ranks.k + ranks.m) (h_gap : ranks.k + ranks.t + 1 ≤ weights.halfGap)
    (hkt : ranks.k ≤ ranks.t) (hk : 0 < ranks.k)
    (hj : j ∈ Set.Icc 1 ranks.m)
    (h_window : 2 * ranks.m * (2 * weights.halfGap) ≤ 2 * weights.halfGap ^ 2)
    (h_above : ∀ v, 2 * weights.halfGap ^ 2 + ranks.t < weights.weight j v) :
    IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight
      (card r) O.rankDiff fun σ : F →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)) := by
  refine isMainSummandWeights_of_piecewiseHCParam
    (by simpa only [Fintype.card_fin] using Fintype.card_congr number)
    h_diff h_odd h_weight ?_ h_parameter h_step h_ranks h_gap hkt hk hj h_window h_above
  intro v q hq
  simpa only [hcParameter, diagramWeight_apply, Nat.cast_sum] using
    DiscreteSeries.twice_param_eq_hcParameter_of_strictAnti number hκ v (h_anti v) q hq

/-- The target parameter built from the base weights supplies the shifted
Hodge--Tate weights of the main summand at each allowed lift index. -/
lemma isMainSummandWeights_of_targetParameterAt
    {F : Type} [Field F] [CMType F] [WeilData F]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair F r n} {κ : Weight F} {ranks : LiftRankBounds} {j halfGap : ℕ}
    (base : NumberField.InfinitePlace F → ℕ)
    (number : r ≃ Fin ranks.r)
    (hκ : IsHCParam κ.1 κ.2 (fun v ↦ paramWAt number (SchurModule.targetParameterAt ranks.k (base v) halfGap)))
    (h_diff : O.rankDiff = ranks.t) (h_odd : Odd ranks.t)
    (h_weight : ∀ v, O.weight v = -(SchurModule.liftWeightAt (base v) halfGap j : ℤ))
    (h_ranks : ranks.r + 1 = ranks.k + ranks.m) (h_gap : ranks.k + ranks.t + 1 ≤ halfGap)
    (hkt : ranks.k ≤ ranks.t) (hk : 0 < ranks.k) (hj : j ∈ Set.Icc 1 ranks.m)
    (h_window : 2 * ranks.m * (2 * halfGap) ≤ 2 * halfGap ^ 2)
    (h_above : ∀ v, 2 * halfGap ^ 2 + ranks.t < SchurModule.liftWeightAt (base v) halfGap j) :
    IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k halfGap
      (fun i v ↦ SchurModule.liftWeightAt (base v) halfGap i)
      (card r) O.rankDiff fun σ : F →+* ℂ ↦ (jumps κ (card r) σ).map fun x : ℤ ↦
        x - ((card r - O.rankDiff) / 2 - cmSign σ * O.weight (NumberField.InfinitePlace.mk σ)) := by
  refine isMainSummandWeights_of_numberedPiecewiseHCParam
    (weights := ⟨halfGap, fun i v ↦ SchurModule.liftWeightAt (base v) halfGap i⟩)
    (parameter := fun v ↦ SchurModule.targetParameterAt ranks.k (base v) halfGap)
    number hκ (fun v ↦ SchurModule.strictAnti_targetParameterAt _ _ _ (by omega))
    h_diff h_odd h_weight (fun v i ↦ SchurModule.targetParameterAt_eq _ _ _ _) ?_
    h_ranks h_gap hkt hk hj h_window h_above
  intro i v
  simp only [SchurModule.liftWeightAt, SchurModule.shiftedWeightAt]
  ring

end GoodTwists.Selmer
