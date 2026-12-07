module

public import AutomorphicTheory.ThetaLift.Chains.RowChainBranchingPairings
public import AutomorphicTheory.ThetaLift.Chains.RowChainParameters
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AlgebraicLevelFamilies
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BranchingPairingBounds
public import AutomorphicTheory.ThetaLift.Grid.EdgeVacuumData
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.ThetaLift.Chains.PathWeights
public import AutomorphicTheory.ThetaLift.PathPeriods.PeriodFactors
public import AutomorphicTheory.ThetaLift.Grid.GridSpaces
public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Interlacing weights and the last path datum
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

namespace Exchange
end Exchange

@[expose] public section


open ThetaLift


open Rows

open DiscreteSeries.Exchange

noncomputable section

/-! ## Branching pairing of interlacing weights of GL(n+1) and GL(n) -/


namespace DiscreteSeries

/-- Increasing the rank by twice the step and the lift weight by the gap
changes the determinant weight by the step minus the gap. -/
lemma gridWeightAt_eq_add_gap_sub_step (z : Bool) (r w step gap : ℕ) (h_step : step ≤ gap) :
    gridWeightAt z r w = gridWeightAt z (r + 2 * step) (w + gap) + (gap - step : ℕ) := by
  unfold gridWeightAt
  omega

end DiscreteSeries

namespace ThetaLift

open Fintype
open NumberField (InfinitePlace)


/-- The sorted halves of the initial definite parameter determine its columns.
Prescribed column multiplicities at higher ranks propagate this weight along the path. -/
lemma pathWeights_of_columnsFromHalves
    {E : Type} [Field E] [NumberField E] {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [DecidableEq (ι 0)]
    (lowerWeight upperWeight : ℕ → InfinitePlace E → ℤ)
    (l : ∀ j, InfinitePlace E → ι j → ℤ) {s : ι 0 → ℤˣ} {m d c : ℕ}
    (hm : 1 ≤ m) (h_rank : StrictMono fun j ↦ card (ι j))
    (h_gap : ∀ w, (toHCParam s (l 0 w)).HasGap c)
    (h_weight : ∀ j w, lowerWeight j w = upperWeight (j + 1) w + d)
    (h_edge : ∀ j, j + 1 ≤ m →
      ParamsCorrespond (lowerWeight j) (upperWeight j) (l j) (l (j + 1)) 1 1) :
    let κ := lastPathColumnsFromHalves ι d (upperWeight 0) (l 0)
    (∀ j, IsLiftWeight (ι j) (ι (j + 1)) κ (upperWeight j)
      (liftSourceDetExp (ι j) κ (upperWeight j))) ∧
    (∀ j, lowerWeight j = liftSourceDetExp (ι (j + 1)) κ (upperWeight (j + 1))) ∧
    ∀ j ≤ m, IsHCParam κ (liftSourceDetExp (ι j) κ (upperWeight j)) (l j) := by
  dsimp only [lastPathColumnsFromHalves]
  obtain ⟨h_first, h_above⟩ := columnsFromHalves_spec
    (fun _ ↦ (Set.range fun j ↦ card (ι j)).indicator (fun _ ↦ d)) h_gap
    (Exchange.le_div_two_add_of_paramsCorrespond (h_edge 0 hm) (h_rank one_pos))
  exact pathWeights_of_columnMultiplicities _ lowerWeight upperWeight l
    h_rank h_above h_weight h_first h_edge

/-- One rank step and one weight step propagate the column data along a grid row.
The comparison between layers two steps apart gives the determinant shift. -/
lemma lastPathWeights_of_gridStages
    {E : Type} [Field E] [NumberField E] {n : ℕ → Type}
    [∀ j, Fintype (n j)] [DecidableEq (n 0)]
    {s : n 0 → ℤˣ} (z : Bool) (t gap m : ℕ)
    (weight : ℕ → InfinitePlace E → ℕ) (l : ∀ j, InfinitePlace E → n j → ℤ)
    (ht : 0 < t) (hm : 1 ≤ m)
    (h_rank : ∀ j, card (n (j + 1)) = card (n j) + (t + z.toNat))
    (h_step : t + z.toNat ≤ gap)
    (h_weight : ∀ j w, weight (j + 1) w = weight j w + gap)
    (h_gap : ∀ w, (toHCParam s (l 0 w)).HasGap gap)
    (h_edge : ∀ j, j + 1 ≤ m →
      ParamsCorrespond
        (fun w ↦ gridWeightAt z (card (n j)) (weight j w))
        (fun w ↦ gridWeightAt z (card (n (j + 1))) (weight j w)) (l j) (l (j + 1)) 1 1) :
    let lower (j : ℕ) (w : InfinitePlace E) := gridWeightAt z (card (n j)) (weight j w)
    let upper (j : ℕ) (w : InfinitePlace E) := gridWeightAt z (card (n (j + 1))) (weight j w)
    let κ := lastPathColumnsFromHalves n (gap - t - z.toNat) (upper 0) (l 0)
    (∀ j, IsLiftWeight (n j) (n (j + 1)) κ (upper j)
      (liftSourceDetExp (n j) κ (upper j))) ∧
    (∀ j, lower j = liftSourceDetExp (n (j + 1)) κ (upper (j + 1))) ∧
    ∀ j ≤ m, IsHCParam κ (liftSourceDetExp (n j) κ (upper j)) (l j) := by
  intro lower upper κ
  have h_mono : StrictMono fun j ↦ card (n j) :=
    strictMono_nat_of_lt_succ fun j ↦ by
      rw [h_rank]
      omega
  refine pathWeights_of_columnsFromHalves (s := s) (m := m) (d := gap - t - z.toNat) (c := gap)
    lower upper l hm h_mono h_gap ?_ h_edge
  intro j w
  have h_rank_two : card (n (j + 1 + 1)) = card (n j) + 2 * (t + z.toNat) := by
    rw [h_rank (j + 1), h_rank j]
    ring
  dsimp only [lower, upper]
  rw [h_rank_two, h_weight, Nat.sub_sub]
  exact gridWeightAt_eq_add_gap_sub_step z _ _ _ _ h_step


/-- A node in a nonzero column is standard when the signs are positive and its lower
first-column space is standard. All other spaces in the column are signed coordinate spaces. -/
lemma isStd_gridNodeSpace_succ {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    {ι : Bool → ℕ → ℕ → Type} [∀ z i j, Fintype (ι z i j)] [∀ z i j, DecidableEq (ι z i j)]
    (ε : (z : Bool) → ℕ → (i j : ℕ) → ι z i j → ℤˣ)
    (lowerColumn : ∀ j, Space E (ι false 0 j) (ε false 0 0 j))
    (upperOrigin : Space E (ι true 0 0) (ε true 0 0 0))
    (h_origin : ∀ z o, -(ε z o 0 0) = ε z (o + 1) 0 0)
    {z : Bool} {i j : ℕ} (h_col : (lowerColumn (j + 1)).IsStd)
    (h_sign : ε z 0 i (j + 1) = 1) :
    (gridNodeSpace ε lowerColumn upperOrigin h_origin 0 z i (j + 1)).IsStd := by
  cases i with
  | zero =>
    cases z
    · exact h_col
    · exact isStd_signedSpace h_sign
  | succ i => cases z <;> exact isStd_signedSpace h_sign

end ThetaLift

end
