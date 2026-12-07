module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.Data.IndexCounts
public import MainProof.Data.PrincipalForms -- shake: keep
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.TwistLevelPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.Defs
public import MainProof.Data.LiftCharacters
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# The descent pair of the row lift

The data of the row lift give the pair from `W_j` to the definite space
on the initial row basis extended by `Fin t`. The Harish-Chandra parameters of the two spaces
satisfy the correspondence for this pair.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Ideal Seesaw

variable {P : Parameters} (D : AdmissibleData P)

local notation "ιW" => RowBasisIndex (D.n 0) D.m
local notation "rowNumber" => Equiv.trans (rowBasisNumber (D.n 0) D.m) (finCongr D.card_rowIndex)

variable (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) {s : ιW → ℤˣ}
  (V : Space D.E ιW s) {w : FinPlace D.E}

/-- The j-th descent pair (`ThetaLift.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character
μ_j⁰ϑ of weight −w_j, and the places `AdmissibleData.levelPlaces`. The basis vectors of sign + are
numbered by `rowBasisNumber`, those of sign − in the reverse order. Let ς_τ denote the target
parameter `SchurModule.targetParameterAt`. The column count `colsPlus` at height i is the positive
part of ς_τ(i − 1) − max(ς_τ(i), (t − 1)/2 − w_j(τ)) − 1. The column count `colsMinus` at height i is
the positive part of
min(ς_τ(r − i − 1), −w_j(τ) − (t − 1)/2) − ς_τ(r − i) − 1. -/
def descentPair : DescentPair D.E ιW (ιW ⊕ Fin D.t) :=
  DescentPair.ofSignedSpaceWithBlock (D.levelPlaces ϑ) (D.signsW j) rowNumber
    (fun τ ↦ targetParameterAt D.k (D.weight τ) D.halfGap) (D.liftChar ϑ j)
    (fun τ ↦ (D.liftWeight j τ : ℤ)) (D.hasWeight_liftChar (ϑ := ϑ) (j := j))
    (fun _ hw ↦ D.liftTamePart_eq_one_of_notMem_levelPlaces ϑ j hw) D.t_odd.pos

/-- `(D.descentPair ϑ j).colsPlus τ` counts positive columns using the cut `t / 2 - w_j(τ)`. -/
lemma descentPair_colsPlus (τ : D.Φ) :
    (D.descentPair ϑ j).colsPlus τ =
      positiveColumnCounts (targetParameterAt D.k (D.weight τ) D.halfGap)
        ((D.t : ℤ) / 2 - D.liftWeight j τ) :=
  rfl

/-- `(D.descentPair ϑ j).colsMinus τ` counts negative columns using the cut `-w_j(τ) - t / 2`. -/
lemma descentPair_colsMinus (τ : D.Φ) :
    (D.descentPair ϑ j).colsMinus τ =
      negativeColumnCounts (targetParameterAt D.k (D.weight τ) D.halfGap)
        (-(D.liftWeight j τ : ℤ) - (D.t : ℤ) / 2) D.r :=
  rfl

end AdmissibleData

/-! ## Standard data -/

namespace AdmissibleData

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : AdmissibleData P)

local notation "ιW" => RowBasisIndex (D.n 0) D.m

private lemma descentPair_signs_apply (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (j : D.LiftIndex) (x : D.RowIndex) :
    (D.descentPair ϑ j).signs x =
      if D.posRank j ≤ (D.basisNumber x : ℕ) then -1 else 1 := rfl

private lemma posRank_eq_k_add_stage_sub_one (j : D.LiftIndex) :
    D.posRank j = D.k + (j : ℕ) - 1 := rfl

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
  let number : D.RowIndex ≃ Fin (card D.RowIndex) :=
    D.basisNumber.trans (finCongr D.card_rowIndex.symm)
  let ς (τ : D.Φ) := targetParameterAt D.k (D.weight τ) D.halfGap
  have h_param : (fun τ ↦ paramWAt number (ς τ)) = D.paramW := rfl
  have h_number (x : D.RowIndex) : (number x : ℕ) = (D.basisNumber x : ℕ) := rfl
  have h_signs (x : D.RowIndex) : O.signs x = if (number x : ℕ) < a then 1 else -1 := by
    simp only [O, a, descentPair_signs_apply D, ← h_number x, ← not_lt, ite_not]
  have h_cut : a ∈ Ioc 0 (card D.RowIndex) := by
    simp only [a, mem_Ioc, D.card_rowIndex, posRank_eq_k_add_stage_sub_one D]
    have hj_min := j.property.1
    have hj_max := j.property.2
    have h_rank := D.r_add_one
    have hk := D.k_pos
    omega
  have h_weight (τ : D.Φ) : O.weight τ = -(D.liftWeight j τ : ℤ) := rfl
  have h_side (τ : D.Φ) (q : ℕ) :
      if q < a then (D.t : ℤ) / 2 < ς τ q - O.weight τ
      else ς τ q - O.weight τ < -((D.t : ℤ) / 2) := by
    apply DescentPair.sub_weight_bounds_of_gap (gap := D.halfGap)
    · have h_gap := D.k_add_t_add_one_le_halfGap
      omega
    · simpa only [h_weight, sub_neg_eq_add] using D.targetParameter_add_liftWeight_gap j τ q
  have h_columns (τ : D.Φ) :
      O.colsPlus τ = positiveColumnCounts (ς τ) ((D.t : ℤ) / 2 + O.weight τ) ∧
      O.colsMinus τ = negativeColumnCounts (ς τ) (O.weight τ - (D.t : ℤ) / 2) (card ιW) := by
    rw [card_rowIndex, h_weight]
    exact ⟨by simpa only [ς, sub_eq_add_neg] using D.descentPair_colsPlus ϑ j τ,
      D.descentPair_colsMinus ϑ j τ⟩
  rw [← h_param]
  refine O.fitsParams_of_descentCentres number a D.t j (D.gap - D.t - 2) ς
    (fun τ l ↦ D.liftWeight l τ) j.prop.1 h_cut
    (by rw [card_rowIndex_sum_fin, card_rowIndex])
    (by simpa only [card_rowIndex] using D.r_odd) D.t_odd ?_ h_signs
    (fun x ↦ calc
      O.numbering x = (if O.signs x = 1 then (number x : ℕ) else D.r - 1 - number x) := rfl
      _ = _ := congrArg (fun r ↦ if O.signs x = 1 then (number x : ℕ) else r - 1 - number x)
        D.card_rowIndex.symm)
    D.targetParameter_strictAnti
    h_weight h_side h_columns ?_
  · have h_size : 500 * (D.r + (D.r + D.t)) ^ 3 + D.t + 2 ≤ D.gap :=
      D.nat_le_of_hasLogBound
    rw [gapThreshold, Fintype.card_sum, card_rowIndex_sum_fin, card_rowIndex, Nat.add_zero]
    omega
  · intro τ
    have h_centre : (.inr (j - 1) : ℕ ⊕ ℕ) ∈ (D.gridCentres τ false).centres := by
      simpa [gridCentres] using Nat.sub_one_lt_of_le j.prop.1 j.prop.2
    rw [card_rowIndex]
    exact (D.isSeparated_gridCentres τ false).subset (singleton_subset_iff.2 h_centre)

end AdmissibleData

end
