module

public import MainProof.UpperBound.ShortProjectedPoincareSpan.Bounds
public import MainProof.Data.PoincareMap

import MainProof.Data.LevelsAndForms
import MainProof.Data.ThetaLifts
public import MainProof.Data.ThetaLifts

public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.PrimeLosses
public import MainProof.Data.PrimeLosses.PrimeLossSums
public import MainProof.Data.LevelsAndForms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamifiedShortSpanning
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincareNorm
public import AutomorphicTheory.ThetaLift.Size.CompositeLiftSize
public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Size.ChainSize
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Chains.CompositeLogErrors
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.DirichletL.LegendrePrimeSum
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum
public import AutomorphicTheory.ThetaLift.Chains.ProjectedLiftSpanning

public import MainProof.UpperBound.ShortProjectedPoincareSpan.Growth
public import MainProof.UpperBound.ShortProjectedPoincareSpan.Projection
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-! # Spanning by short projected Poincaré lifts -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters UnitaryGroups.Space Stirling

variable {P : Parameters} (D : AdmissibleData P)

/-- The initial diagram and source rank contribute at most `k f + f a` boxes. -/
private lemma sourceRank_mul_places_add_boxes_le :
    Fintype.card (D.X 0) * D.f + boxes D.liftColumnCounts (Fintype.card (D.X 0)) ≤
      D.k * D.f + D.f * D.a := by
  have hRankZero : Fintype.card (D.X 0) = D.k := (D.card_X 0).trans D.n_apply_zero
  have h : boxes D.liftColumnCounts (Fintype.card (D.X 0)) ≤ D.f * D.a := by
    simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦
      sum_height_mul_columnCountsAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1) τ hRankZero
  simpa only [hRankZero] using Nat.add_le_add_left h (D.k * D.f)

variable {scale : ℂˣ}

open NumberField in
/-- If `D.shortSpanningThreshold ≤ exp B`, the ramified forms with `GaugeLe 1 1 φ.val.val`
at every prime span the ramified source even with the squared-norm bound
`D.projectedPoincareClassFactor * exp (D.shortRestrictedCompositeLiftLogNormSqBound B)`
on every translated projected lift at every complex conjugate. -/
private theorem span_integral_at_primes_with_short_projected_normSq_le {g₀ : GInf D.E (D.signsY 0)}
    {t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ}
    (h_scale : IsSeesawScale t₀ g₀ scale)
    (B : ℝ) (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ : D.RamifiedSourceForm |
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], GaugeLe 1 1 φ.val.val) ∧
      ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
        (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
          D.projectedPoincareClassFactor * exp (D.shortRestrictedCompositeLiftLogNormSqBound B)} = ⊤ := by
  classical
  obtain ⟨Ψ, hSeesaw, hUpper⟩ := D.exists_untwistedCompositeLift_with_shortNormSqBound h_scale B
  let columns := D.liftColumnCounts
  let S := D.piNPlaces.attach
  have h_card : #D.piNPlaces = D.f := card_placesDividingLevelGenerator D.N_modEq_one_conductor D.piN_mul_star
  have hBoxes := D.sourceRank_mul_places_add_boxes_le
  have hRange : D.RamifiedSourceForm =
      (AutomorphicForm.centralDifferenceProduct (κ := columns) (e := D.lastEntry 0)
        (K := D.levelX 0) S D.scalingGenerator).range := by
    have hOp : D.ramifyingOp S = AutomorphicForm.centralDifferenceProduct S D.scalingGenerator := rfl
    rw [D.ramifiedSourceForm_eq_range, ← hOp]
    congr 2
  have hThreshold : 4 ^ #S * (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ exp B := by
    simpa only [S, card_attach, h_card, shortSpanningThreshold] using hB
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  let projCoeff (u : D.chosenGL) : ℂ := Nat.card D.chosenGL * D.e₀.coeff u
  let project (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :=
    (D.Θ 1 (D.goodProjTranslate s z)) g
  let translate (s u : D.chosenGL) (g : Gf D.E (D.Y D.m)) :=
    g * ThetaLift.liftFirstBlockResidue (T := Fin D.t) (D.levelPlaces ClassField.TameChar.one) D.m (u * s)
  let K_target := blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
    (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)
  have hSpan := ThetaLift.span_integral_with_bounded_projectedLifts_of_centralDifferences
    (κ₀ := columns) (e₀ := D.lastEntry 0) (K₀ := D.levelX 0)
    (B := B) (J := D.shortRestrictedCompositeLiftLogNormSqBound 0) K_target S D.scalingGenerator
    (fun w _ ↦ mem_of_le_of_mem inf_le_left (AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := D.X 0) w.val
      (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)))
    D.classAut_levelX_zero_eq_bot P.conductor_mem_differentIdeal hBoxes
    hThreshold D.RamifiedSourceForm hRange
    ((D.poincareAt g₀ t₀).comp D.RamifiedSourceForm.subtype) (D.lowerChain ClassField.TameChar.one)
    project projCoeff translate D.lowerChain_goodProjTranslate_apply scale (fun φ ↦ compositeLift ClassField.TameChar.one Ψ φ)
    hSeesaw (by simpa only [shortRestrictedCompositeLiftLogNormSqBound, zero_add] using hUpper)
  refine eq_top_mono (span_mono ?_) hSpan
  rintro φ ⟨hInt, hBound⟩
  refine ⟨hInt, fun s σ ↦ ?_⟩
  let scaledSource : D.SourceForm := (scale⁻¹ : ℂˣ).val • (φ : D.SourceForm)
  have hP : D.poincareAt g₀ t₀ scaledSource =
      (scale⁻¹).val • D.poincareAt g₀ t₀ φ := map_smul _ _ _
  have h_e₀_central := D.isCentralProj_e₀
  have hClass : Nat.card (StdClasses K_target) *
      (∑ u : D.chosenGL, ‖σ (projCoeff u)‖) ^ 2 ≤ D.projectedPoincareClassFactor :=
    h_e₀_central.mul_sq_sum_norm_map_card_mul_coeff_le σ (Nat.cast_nonneg _)
  calc
    _ ≤ Nat.card (StdClasses K_target) *
        (∑ u : D.chosenGL, ‖σ (projCoeff u)‖) ^ 2 * exp (D.shortRestrictedCompositeLiftLogNormSqBound B) := by
      have hNormSq : (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ =
          classSum stdRatPoints K_target
            (fun g ↦ weylNormSq (σ ∘ project s (D.poincareAt g₀ t₀ scaledSource) g)) := rfl
      rw [hNormSq, hP]
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
        shortRestrictedCompositeLiftLogNormSqBound, zero_add] using hBound s σ
    _ ≤ D.projectedPoincareClassFactor * exp (D.shortRestrictedCompositeLiftLogNormSqBound B) :=
      mul_le_mul_of_nonneg_right hClass (exp_nonneg _)

variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

include h_scale in
open NumberField in
/-- If `D.shortSpanningThreshold ≤ exp B`, the forms in `D.integralRamified` satisfying
`(D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
exp (D.shortProjectedLiftLogNormSqBound B)` for every `s` and `σ` span
`D.RamifiedSourceForm`. -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
        exp (D.shortProjectedLiftLogNormSqBound B)} = ⊤ := by
  classical
  refine eq_top_mono (span_mono ?_) (D.span_integral_at_primes_with_short_projected_normSq_le h_scale B hB)
  rintro φ ⟨hInt, hBound⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, hInt ι.1⟩
  calc
    _ ≤ D.projectedPoincareClassFactor * exp (D.shortRestrictedCompositeLiftLogNormSqBound B) := hBound s σ
    _ = exp (D.shortRestrictedCompositeLiftLogNormSqBound B + log D.projectedPoincareClassFactor) := by
      rw [exp_add (D.shortRestrictedCompositeLiftLogNormSqBound B) (log D.projectedPoincareClassFactor),
        exp_log D.projectedPoincareClassFactor_pos, mul_comm]
    _ = _ := by rw [D.shortRestrictedCompositeLiftLogNormSqBound_add_log_classFactor]

end AdmissibleData

end
