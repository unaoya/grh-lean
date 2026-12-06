module

public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.General.GaugeLatticeSum
public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.MarkedPlaces
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.CyclotomicPlaceOrder
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts
public import MainProof.LowerBound.NormalizedChainVolume.NearPairs
public import MainProof.Data.PrimeLossBounds
public import AutomorphicTheory.ThetaLift.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import AutomorphicTheory.ThetaLift.Divisibility.RestrictedChainValuation
public import AutomorphicTheory.ThetaLift.Kernels.SplitHecke
public import AutomorphicTheory.ThetaLift.UpperRow.HeckeTransfer
public import Representations.SchurModule.YoungDiagram.General.SourceBoxCounts
public import AutomorphicTheory.ThetaLift.Divisibility.NeighborLiftValuation
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes
public import Representations.SchurModule.YoungDiagram.Sizes.MarkedDiagramCounts
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
public import AutomorphicTheory.ThetaLift.Divisibility.PrimeLossTotals
public import Foundations.Analysis.General.Analysis.HarmonicSums
import Foundations.Analysis.General.Analysis.HarmonicSums

/-!
# Diagram comparison loss at small nonsplit primes

The column diagrams at the standard lift stages contribute to the prime loss budget.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

public section

open Selmer

namespace AdmissibleData

open Finset Real

variable {P : Parameters} (D : AdmissibleData P)

open Finset Real in
/-- The bound for `diagramComparisonLoss` is the sum of the accumulated error, low-column
allowance, ramified overlap allowance and factorial loss. -/
private lemma _root_.ThetaFunction.diagramComparisonLoss_le_of_lowColumnCount_le
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] (d p N : ℕ) [Fact d.Prime] [Fact p.Prime]
    (columns : Φ → ℕ → ℕ) (partner : ℕ → Equiv.Perm Φ) (S : Finset Φ)
    (weight : Φ → ℕ) (cutoff ε overlapBound : ℝ)
    (h_low : ∀ τ, (lowColumnCount columns N τ : ℝ) ≤ weight τ + ε)
    (h_overlap : p = d → ∀ τ, columnBoxOverlapBound p columns N S τ (partner 0 τ) 0 ≤
      3 * overlapBound) :
    diagramComparisonLoss d p N columns partner S cutoff ε ≤
      piPrimeValuation d p * Fintype.card Φ * Nat.clog p ⌈cutoff⌉₊ * (2 * ε) +
        gammaPrime d p * (∑ τ : Φ, ((weight τ : ℝ) + ε)) +
        (if p = d then 1 / 2 * (Fintype.card Φ * (3 * overlapBound)) else 0) +
        Fintype.card Φ * (N ^ 3 * (1 + logb p (max (boxes columns N) 1 : ℕ))) := by
  unfold diagramComparisonLoss
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ ↦ h_low τ) (gammaPrime_nonneg d p)
  · split_ifs with hp
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        (sum_le_sum (s := univ) fun τ _ ↦ h_overlap hp τ)
    · exact le_rfl
  · exact (directionJetFactorialLoss_le p _ N (boxes columns N)).trans_eq (by ring)

open Nat in
/-- At a small nonsplit prime, the total diagram comparison loss without erasure
is bounded by five times the degree and long-row weight divided by the prime. -/
lemma liftDiagramComparisonLoss_le_at_smallNonsplit {p : ℕ} [q : Fact p.Prime]
    (hp : D.IsSmallNonsplit p) : D.liftDiagramComparisonLoss p ≤ 5 * D.f * D.a / p := by
  classical
  simp only [liftDiagramComparisonLoss, diagramComparisonLossSum]
  refine Analysis.sum_range_le_of_le_div (HasLogBound.pos D : (0 : ℝ) < D.m).ne' ?_
  intro j hj
  have hj := mem_range.1 hj
  have h_stage :
      diagramComparisonLoss P.d p (D.n (j + 1)) D.liftColumnCounts
        (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60) ≤
          D.f * (5 * (D.a / p / D.m)) := by
    let pr (e : ℕ) : Equiv.Perm D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ e))
    have := D.hasLogUpper_of_le (D.n_mono hj)
    have h_low (τ : D.Φ) :
        (lowColumnCount D.liftColumnCounts (D.n (j + 1)) τ : ℝ) ≤ D.weight τ + D.x ^ 60 :=
      (lowColumnsAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1) (D.n (j + 1)) τ).trans (by
        have h_weight := D.liftWeight_le_weight_add (D.nat_le_of_hasLogBound : 1 ≤ 2 * D.m) τ
        grw [h_weight, add_assoc,
          (D.le_of_hasLogBound : D.x ^ 42 + D.n (j + 1) * D.gap ≤ D.x ^ 60)])
    have h_lowBox (τ : D.Φ) := lowBoxesAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
      (D.n (j + 1)) τ (D.weight τ) D.x
      (D.liftWeight_le_weight_add D.nat_le_of_hasLogBound τ) D.le_of_hasLogBound
    have h_rank : 1 < D.n (j + 1) := by grind [n_apply]
    have h_columns_at_d (τ : D.Φ) :
        (lowColumnCount D.liftColumnCounts (D.n (j + 1)) τ : ℝ) ≤ D.a / P.d / D.m :=
      (h_low τ).trans D.le_of_hasLogBound
    have h_boxes_at_d (τ : D.Φ) (hτ : τ ∉ D.bPlaces) :
        (lowBoxCount D.liftColumnCounts (D.n (j + 1)) τ : ℝ) ≤ D.a / P.d / D.m :=
      (h_lowBox τ).trans (by simpa [cast_weight, hτ] using D.le_of_hasLogBound)
    have hp_size : D.HasLogUpper p D.logX₁ := D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
    set u : ℝ := D.a / p / D.m with hu
    have hv_le : piPrimeValuation P.d p ≤ 1 := piPrimeValuation_le_one P.d p
    have h_err : piPrimeValuation P.d p * (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) ≤ u := by
      grw [hv_le, one_mul, clog_le_of_le_pow (Nat.lt_pow_self q.out.one_lt).le,
        Nat.ceil_lt_add_one (HasLogBound.pos D).le]
      exact D.le_of_hasLogBound
    have h_count : D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.liftColumnCounts (D.n (j + 1))) 1 : ℕ)) ≤
      u := by
      have h_logBudget : 1 + Real.log (D.f * (D.a : ℝ) + D.f * (D.M : ℝ) + 1) /
          (1 / 2) ≤ D.logB ^ 2 := D.le_of_hasLogBound
      have h_log := one_add_logb_boxesAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
        (p := p) (N := D.n (j + 1)) (M := D.M) D.logB h_rank
        (fun τ ↦ (h_lowBox τ).trans D.le_of_hasLogBound) h_logBudget
      grw [h_log]
      exact D.le_of_hasLogBound
    have h_jetError := mul_le_mul_of_nonneg_left h_count (D.f.cast_nonneg (α := ℝ))
    have h_col : gammaPrime P.d p * ∑ τ : D.Φ, ((D.weight τ : ℝ) + D.x ^ 60) ≤ D.f * u := by
      have hp_two : (2 : ℝ) ≤ p := mod_cast q.out.two_le
      have hp_one : (1 : ℝ) < p := one_lt_two.trans_le hp_two
      have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p :=
        (div_le_div_iff₀ (sub_pos.2 hp_one) (zero_lt_one.trans hp_one)).2 (by linarith)
      have h_column (τ : D.Φ) :
          gammaPrime P.d p * (D.weight τ + D.x ^ 60) ≤ u := calc
        _ ≤ 2 / p * (D.weight τ + D.x ^ 60) := by
          grw [gammaPrime_le_one_div, h_inv]
        _ ≤ u := by
          rw [hu, div_mul_eq_mul_div, div_right_comm]
          exact div_le_div_of_nonneg_right D.le_of_hasLogBound p.cast_nonneg
      rw [Finset.mul_sum]
      simpa [f, Core.numInfPlaces] using sum_le_sum (s := univ) fun τ _ ↦ h_column τ
    have h_overlap (h_ram : p = P.d) (τ : D.Φ) :
        columnBoxOverlapBound p D.liftColumnCounts (D.n (j + 1)) ∅ τ (pr 0 τ) 0 ≤
          3 * (D.a / P.d / D.m : ℝ) := by
      subst p
      let τ' := P.partner D.towerExp P.d 0 τ
      have h_class : P.placeClass ⟨towerDeg D.towerExp, rfl⟩ τ' ≠ P.placeClass
          ⟨towerDeg D.towerExp, rfl⟩ τ :=
        fun h_eq ↦ P.ne_d_of_placeClass_eq D.towerExp h_eq rfl
      have h_row :
          (heightOneColumns (eraseHeightOne D.liftColumnCounts ∅) (D.n (j + 1)) τ : ℝ) = 0 ∨
          (heightOneColumns (eraseHeightOne D.liftColumnCounts ∅) (D.n (j + 1)) τ' : ℝ) = 0 := by
        obtain h | h : τ ∉ D.aPlaces ∨ τ' ∉ D.aPlaces := by grind [aPlaces]
        · exact .inl (by simp [heightOneColumns_eraseHeightOne_at_rank D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
            h_rank, h])
        · exact .inr (by simp [heightOneColumns_eraseHeightOne_at_rank D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
            h_rank, h])
      have h_box : τ ∉ D.bPlaces ∨ τ' ∉ D.bPlaces := by
        grind [placeClass_of_mem_bPlaces]
      exact columnBoxOverlapBound_zero_le P.d D.liftColumnCounts (D.n (j + 1)) ∅ τ τ'
        (h_columns_at_d τ) (h_columns_at_d τ') h_row
        (h_box.imp (h_boxes_at_d τ) (h_boxes_at_d τ'))
    have h_ramified :
        (if p = P.d then 1 / 2 * (D.f * (3 * (D.a / P.d / D.m : ℝ))) else 0) ≤
          D.f * (2 * u) := by
      split_ifs with hp
      · subst p
        rw [hu]
        nlinarith [show 0 ≤ (D.f : ℝ) * (D.a / P.d / D.m) by positivity]
      · positivity
    have hf : Fintype.card D.Φ = D.f := rfl
    refine (ThetaFunction.diagramComparisonLoss_le_of_lowColumnCount_le P.d p (D.n (j + 1))
      D.liftColumnCounts pr ∅ D.weight D.x₁ (D.x ^ 60) (D.a / P.d / D.m) h_low h_overlap).trans ?_
    rw [hf]
    linarith [mul_le_mul_of_nonneg_left h_err (Nat.cast_nonneg (α := ℝ) D.f)]
  exact h_stage.trans_eq (by ring)

end AdmissibleData

end
