module

import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedImageInvariance
import AutomorphicTheory.ThetaLift.Divisibility.MarkedLiftLossBounds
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
public import MainProof.Data.LiftColumnCounts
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
public import MainProof.Data.NearPairs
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
# Standard diagram and marked losses

| Notation | Lean |
| --- | --- |
| `x₁`, the cutoff for small nonsplit primes | `cutoff : ℝ` |
| `W(τ)`, the weight at the infinite place `τ` | `W : Φ → ℕ` |
| `pr e`, multiplication by the partner place of exponent `e` | `pr : ℕ → Equiv.Perm Φ` |
| `κ(τ, h)`, the count of columns of height `h` at `τ` | `κ : Φ → ℕ → ℕ` |

## Relation to the literature

Source: new.
The local losses for the theta lift and its source colength give a single rational-prime
allowance for the product formula.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Finset Real

variable {P : Parameters} (D : AdmissibleData P)

/-- The total column diagram comparison loss over the standard lift stages. -/
abbrev liftDiagramComparisonLoss (p : ℕ) : ℝ :=
  diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.liftColumnCounts
    (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)

open scoped Classical in
/-- The neighbor and colength losses for the full mark at a chosen embedding over `p`.
The nonnegative part of the neighbor loss also covers the branch scaled by the collision exponent. -/
abbrev fullMarkLoss (p : ℕ) [Fact p.Prime] [PadicPlace p] : ℝ :=
  markedLiftLoss D.fullMark (placesInducing D.fullMark) D.aPlaces D.liftColumnCounts
    (fun j ↦ D.n (j + 1)) D.m D.f p (D.transferExponent p) (D.a / D.x₁)
    D.heckeScalingExponent (D.collisionExponent p)

/-- `fullMarkLoss p` at `ι` equals `fullMarkLoss p` at `ι'` when `p` is inert. -/
private lemma fullMarkLoss_eq_of_inert {p : ℕ} [hp : Fact p.Prime] (h_inert : chiK P.d p = -1)
    (ι ι' : PadicPlace p) : @fullMarkLoss P D p hp ι = @fullMarkLoss P D p hp ι' := by
  classical
  let _ := D.cyclotomicPlaceOrder
  let f (i : PadicPlace p) (τ : D.Φ) : FinPlace D.E := letI := i; inducedPlace τ
  let M (i : PadicPlace p) := D.aPlaces.firstConjugateImage (f i)
  let S (i : PadicPlace p) : Finset D.Φ := univ.filter fun τ ↦ f i τ ∈ M i
  have h_div (i : PadicPlace p) (σ τ : D.Φ) : f i σ = (σ / τ) • f i τ := by
    let _ : PadicPlace p := i
    exact (by rw [← inducedPlace_mul, mul_div_cancel] : inducedPlace σ = (σ / τ) • inducedPlace τ)
  have h_eq (σ τ : D.Φ) : f ι σ = f ι τ ↔ f ι' σ = f ι' τ := by
    rw [h_div ι σ τ, h_div ι' σ τ, Parameters.smul_eq_self_iff_of_inert
      (@p_mem_inducedPlace P D.towerExp p hp ι τ) h_inert,
      Parameters.smul_eq_self_iff_of_inert (@p_mem_inducedPlace P D.towerExp p hp ι' τ) h_inert]
  have h_star (σ τ : D.Φ) : f ι σ = star (f ι τ) ↔ f ι' σ = star (f ι' τ) := by
    rw [h_div ι σ τ, h_div ι' σ τ, Parameters.smul_eq_star_iff_of_inert
      (@p_mem_inducedPlace P D.towerExp p hp ι τ) h_inert,
      Parameters.smul_eq_star_iff_of_inert (@p_mem_inducedPlace P D.towerExp p hp ι' τ) h_inert]
  obtain ⟨h_card, h_mem⟩ := D.aPlaces.firstConjugateImage_card_eq_and_mem_iff h_eq h_star
  have hS : S ι = S ι' := filter_congr fun τ _ ↦ h_mem τ
  let scaled (i : PadicPlace p) (w : FinPlace D.E) := letI := i; D.heckeScalingExponent w
  have h_sum (i : PadicPlace p) :
      ∑ w ∈ M i, scaled i w = D.a * #(D.aPlaces ∩ S i) := by
    let _ : PadicPlace p := i
    simpa only [scaled, heckeScalingExponent, Finset.scaledFiberCard_apply, S, inter_filter, inter_univ]
      using D.aPlaces.sum_scaledFiberCard (f i) D.a (M i)
  have h_count : ∑ w ∈ M ι, scaled ι w = ∑ w ∈ M ι', scaled ι' w := by
    rw [h_sum ι, h_sum ι', hS]
  exact AdmissibleData.markedLiftLoss_eq_of_card_and_scalingSum_eq h_card hS h_count D.aPlaces
    D.liftColumnCounts (fun j ↦ D.n (j + 1)) D.m D.f p (D.transferExponent p)
    (D.a / D.x₁) (D.collisionExponent p)

/-- The full mark loss at a chosen embedding, with zero for an empty family. -/
abbrev uniformFullMarkLoss (p : ℕ) [Fact p.Prime] : ℝ :=
  uniformMarkedLiftLoss p (fun ι ↦ letI := ι; D.fullMark) fun ι _ ↦
    letI := ι
    D.fullMarkLoss p

/-- The exceptional loss is the sum of the diagram comparison loss and `D.uniformFullMarkLoss p`.
The uniform diagram error `D.x ^ 60` bounds `D.x ^ 42 + D.n (j + 1) * D.gap` at each column stage.
At an inert prime the full mark loss is independent of the chosen embedding. -/
abbrev exceptionalPrimeLoss (p : ℕ) [Fact p.Prime] : ℝ :=
  exceptionalMarkedLiftLoss P.d p D.m (fun j ↦ D.n (j + 1)) D.liftColumnCounts
    (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) D.x₁ (D.x ^ 60)
    (fun ι ↦ letI := ι; D.fullMark) fun ι _ ↦
      letI := ι
      D.fullMarkLoss p

/-- For inert `p`, `D.uniformFullMarkLoss p` is the full mark loss at every chosen embedding. -/
private lemma uniformFullMarkLoss_eq_of_inert {p : ℕ} [hp : Fact p.Prime]
    (h_inert : chiK P.d p = -1) (ι : PadicPlace p) :
    D.uniformFullMarkLoss p = @fullMarkLoss P D p hp ι :=
  AdmissibleData.uniformMarkedLiftLoss_eq p _ _ ι fun i ↦ D.fullMarkLoss_eq_of_inert h_inert i ι

/-- For inert `p`, the exceptional loss equals the diagram comparison loss plus the full mark
loss computed at any embedding over `p`. -/
lemma exceptionalPrimeLoss_eq_of_inert {p : ℕ} [hp : Fact p.Prime]
    (h_inert : chiK P.d p = -1) (ι : PadicPlace p) :
    D.exceptionalPrimeLoss p = D.liftDiagramComparisonLoss p + @fullMarkLoss P D p hp ι := by
  exact congrArg (fun loss ↦ D.liftDiagramComparisonLoss p + loss)
    (D.uniformFullMarkLoss_eq_of_inert h_inert ι)

end AdmissibleData
