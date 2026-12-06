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

/-!
# Full marked loss at exceptional primes

The transfer, neighboring-place and colength terms bound the marked contribution to the prime loss budget.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

public section

open Selmer

section

/-- A nonnegative upper bound for each marked loss bounds the loss at the
chosen embedding. -/
private lemma AdmissibleData.uniformMarkedLiftLoss_le (p : ℕ) [Fact p.Prime] {I : Type*}
    (marks : PadicPlace p → Finset I) (cost : PadicPlace p → Finset I → ℝ)
    {bound : ℝ} (h_nonneg : 0 ≤ bound) (h_cost : ∀ i, cost i (marks i) ≤ bound) :
    uniformMarkedLiftLoss p marks cost ≤ bound := by
  unfold uniformMarkedLiftLoss
  split_ifs with h
  · exact h_cost (Classical.choice h)
  · exact h_nonneg

end

namespace AdmissibleData

open Finset Real

variable {P : Parameters} (D : AdmissibleData P)

open scoped Classical in
/-- The standard transfer and low-column allowance at `p` is at most `2 * f * a / p`
when there are at most `f` marked places. -/
private lemma markedNeighborAllowance_le {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hp_lt : (p : ℝ) < D.x₁) (h_card : #Λ ≤ D.f) :
    D.m * ((#Λ : ℝ) * D.transferExponent p + #(placesInducing Λ) * (D.a / p / D.m)) ≤
      2 * D.f * D.a / p := by
  have hp_size : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hp_lt.le p.cast_nonneg
  have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_total : (#Λ : ℝ) * D.transferExponent p +
      #(placesInducing Λ) * (D.a / p / D.m) ≤ 2 * D.f * D.a / p / D.m := by
    grw [h_card, transferExponent]
    have h_count : #(placesInducing Λ) ≤ D.f := card_le_univ _
    have h_transfer :
        (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p : ℝ) ≤
          D.f * D.a / D.m := D.le_of_hasLogBound
    have h_places : (↑(#(placesInducing Λ)) * D.a / D.m : ℝ) ≤ D.f * D.a / D.m := by
      gcongr
    have h_scaled :
        (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
          #(placesInducing Λ) * D.a / D.m : ℝ) ≤ 2 * D.f * D.a / D.m :=
      (add_le_add h_transfer h_places).trans_eq (by ring)
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    push_cast
    calc
      _ = (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
          #(placesInducing Λ) * D.a / D.m : ℝ) / p := by
        field_simp [hp_ne, hm]
      _ ≤ (2 * D.f * D.a / D.m : ℝ) / p :=
        div_le_div_of_nonneg_right h_scaled (Nat.cast_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left h_total D.m.cast_nonneg).trans_eq (mul_div_cancel₀ _ hm)

/-- The full mark loss is at most the transfer and low-column allowance plus
the colength bound `(14 * f * a + p / m) / p`. -/
private lemma fullMarkLoss_le {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    let Λ := D.fullMark (p := p)
    D.fullMarkLoss p ≤ D.m * ((#Λ : ℝ) * D.transferExponent p +
      #(placesInducing Λ) * (D.a / p / D.m)) + (14 * D.f * D.a + (p : ℝ) / D.m) / p := by
  classical
  let := D.cyclotomicPlaceOrder
  intro Λ
  have h_cover : NumberFields.IsConjugateCoveringImage Λ D.aPlaces (inducedPlace (p := p)) :=
    Parameters.isConjugateCoveringImage_firstConjugateImage_of_class_one
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) D.aPlaces
      (fun _ ↦ by simp [aPlaces]) he.chiK_eq_neg_one he.odd_o₀
      (D.m_even.two_dvd.trans he.m_dvd_orderOf)
  let h_geometry := h_cover.toIsConjugateDisjointImage
  have hm : (0 : ℝ) < D.m := HasLogBound.pos D
  have hf : (0 : ℝ) < D.f := HasLogBound.pos D
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_source : #D.aPlaces ≤ D.f := Finset.card_le_univ _
  have h_count : #{τ ∈ D.aPlaces | inducedPlace (p := p) τ ∈ Λ} ≤ D.f :=
    (Finset.card_filter_le _ _).trans h_source
  have h_card : #Λ ≤ D.f :=
    (Finset.card_le_card h_geometry.subset_image).trans (Finset.card_image_le.trans h_source)
  have h_ceil : (⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊ : ℝ) ≤ 2 * D.m * D.f * D.a / p + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)
  have h_scale : D.heckeScalingExponent (p := p) = D.aPlaces.scaledFiberCard (inducedPlace (p := p)) D.a := by
    funext l
    simp only [AdmissibleData.heckeScalingExponent, Finset.scaledFiberCard_apply]
  have h_col : D.markedColengthLoss Λ ≤ (14 * D.f * D.a + (p : ℝ) / D.m) / p := by
    calc
      D.markedColengthLoss Λ = (D.m : ℝ) *
          (12 * (D.a * #{τ ∈ D.aPlaces | inducedPlace (p := p) τ ∈ Λ} : ℕ) / (D.m * p) +
            #Λ * ((1 : ℝ) / (D.m ^ 2 * D.f) * ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊)) := by
        simpa only [AdmissibleData.markedColengthLoss, h_scale, AdmissibleData.collisionExponent, ThetaFunction.collisionExponent]
          using Finset.markedColengthLoss_scaledFiberCard_eq D.aPlaces (inducedPlace (p := p)) Λ
            D.a D.m D.f p (D.collisionExponent p)
      _ ≤ (D.m : ℝ) * (12 * (D.a * D.f : ℕ) / (D.m * p) +
          D.f * (1 / (D.m ^ 2 * D.f) * (2 * D.m * D.f * D.a / p + 1))) := by
        gcongr
      _ = (14 * D.f * D.a + (p : ℝ) / D.m) / p := by
        push_cast
        field
  let allowance := (#Λ : ℝ) * D.transferExponent p + #(placesInducing Λ) * (D.a / p / D.m)
  have h_term (j : ℕ) (hj : j < D.m) :
      (#Λ : ℝ) * D.transferExponent p + D.ceilLogLifts p * (∑ σ ∈ placesInducing Λ,
        (lowColumnCount D.liftColumnCounts (D.n (j + 1)) σ : ℝ)) ≤
          allowance + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
    -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
    have hp_size : D.HasLogUpper p D.logX₁ :=
      D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
    have := D.hasLogUpper_of_le (D.n_mono hj)
    obtain ⟨h_inert, -, h_odd, h_order⟩ := he
    have h_mark (v : D.Φ) (hv : v ∈ placesInducing Λ) :
        ∃ u ∈ D.aPlaces, inducedPlace (p := p) v = inducedPlace (p := p) u := by
      classical
      have h_image : inducedPlace (p := p) v ∈ D.aPlaces.image (inducedPlace (p := p)) :=
        h_geometry.subset_image (by simpa using hv)
      obtain ⟨u, hu, h_eq⟩ := Finset.mem_image.1 h_image
      exact ⟨u, hu, h_eq.symm⟩
    have h_small : (D.ceilLogLifts p : ℝ) * (D.a / D.x₁ + D.x ^ 60) ≤ D.a / D.m / D.m :=
      D.le_of_hasLogBound
    have h_large : D.x ^ 60 ≤ D.a / p / D.m := D.le_of_hasLogBound
    exact card_mul_transfer_add_sum_lowColumnCount_at_markedPlaces_le P (p := p)
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) D.k D.t D.gap (D.n (j + 1)) D.m D.a
      D.aPlaces D.bPlaces (placesInducing Λ) D.weight (D.liftWeight 1) D.x D.x₁
      D.nat_le_of_hasLogBound (HasLogBound.pos D) (fun v ↦ by simp [AdmissibleData.aPlaces]) D.placeClass_of_mem_bPlaces
      h_mark D.cast_weight h_inert h_odd h_order
      (fun v _ ↦ D.liftWeight_le_weight_add D.nat_le_of_hasLogBound v)
      D.le_of_hasLogBound h_small h_large #Λ (D.transferExponent p) allowance le_rfl
  have h_neighbor : max 0 (markedNeighborLoss (E := D.E) Λ
      (placesInducing Λ) D.aPlaces D.liftColumnCounts (fun j ↦ D.n (j + 1))
      D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) ≤ D.m * allowance :=
    max_le (by dsimp [allowance]; positivity) (ThetaLift.markedNeighborLoss_le_mul_of_step_le
      Λ (placesInducing Λ) D.aPlaces D.liftColumnCounts (fun j ↦ D.n (j + 1))
      D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁) allowance h_term)
  exact add_le_add h_neighbor h_col

/-- The uniform loss for a full mark at a small exceptional prime is bounded
by seventeen times the degree and long-row weight divided by the prime. -/
lemma uniformFullMarkLoss_le_at_exceptional {p : ℕ} [Fact p.Prime]
    (hp_small : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.uniformFullMarkLoss p ≤ 17 * D.f * D.a / p := by
  classical
  refine AdmissibleData.uniformMarkedLiftLoss_le p _ _ (by positivity) fun ι ↦ ?_
  let _ : PadicPlace p := ι
  have h_p : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hp_small.1.le p.cast_nonneg
  have h_m : (p : ℝ) / D.m ≤ D.f * D.a := D.le_of_hasLogBound
  let := D.cyclotomicPlaceOrder
  have h_card : #(D.fullMark (p := p)) ≤ D.f :=
    (Finset.card_le_card (Finset.firstConjugateImage_subset D.aPlaces
      (inducedPlace (p := p)))).trans (card_image_le.trans (card_le_univ _))
  have h_col : (14 * D.f * D.a + (p : ℝ) / D.m) / p ≤
      (14 * D.f * D.a + (D.f * D.a : ℝ)) / p := by gcongr
  exact (D.fullMarkLoss_le hp_small he).trans
    ((add_le_add (D.markedNeighborAllowance_le hp_small.1 h_card) h_col).trans_eq (by ring))

end AdmissibleData

end
