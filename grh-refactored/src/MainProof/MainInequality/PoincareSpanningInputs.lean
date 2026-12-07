module

import MainProof.Data.LevelsAndForms
import MainProof.Data.PrimeLosses
import MainProof.Data.HermitianSpaces
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodLevelDimension

public import KeyTheorems.PoincareMap.Abstract.ShortTranslateFamilies
public import KeyTheorems.PoincareMap.BesselPoincare.NearIsometry
public import KeyTheorems.PoincareMap.BesselPoincare.Map
public import MainProof.MainInequality.BesselFillingBounds
public import MainProof.MainInequality.SecondMoment
public import KeyTheorems.PoincareMap.SecondMoment
public import KeyTheorems.PoincareMap.SiegelWeil.PrincipalLevelDimension
public import KeyTheorems.PoincareMap.SpanningError
public import Foundations.LinearAlgebra.TheoremB
public import MainProof.Data.PoincareMap
public import MainProof.MainInequality.UpperBoundProjectedPoincare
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
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.Scales
public import MainProof.MainInequality.Sizes
public import MainProof.Data.LevelsAndForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import MainProof.Data.HermitianSpaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.Defs
public import MainProof.MainInequality.GradedLiftSpaces
public import MainProof.MainInequality.LocalBesselSystems
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Weights
public import MainProof.MainInequality.SeesawIdentity.Coefficients

/-!
# Poincaré map inputs for the spanning argument

The near-isometry and second-moment contributions give a common error. A range
identity relates the two nonzero normalizations of the translated projection on ramified forms.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open PoincareMap

noncomputable section

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
open scoped InnerProductSpace

variable {P : Parameters} (D : AdmissibleData P)

/-- The real point and coefficient functional determined by the standard Bessel averages. -/
abbrev poincarePeriodInputs :=
  D.filling_fits.besselPeriodInputs (fun v ↦ (D.besselSystemWithAverage v).2)

/-- The Poincaré map at the point and functional determined by the local averages: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
abbrev poincare : D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  D.filling_fits.rieszMapOfBesselAverages
    (h_dim := inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0))))
    (fun v ↦ (D.besselSystemWithAverage v).2)

/-- The Poincaré map sends a source form `φ` to the Poincaré series of the Bessel function with the
coefficients given by the Bessel coordinates at the class representatives of the central
translate of `φ` by `D.latticeScale 0`. -/
private theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap := by
  have hj_genericConst : WeilData.j * (D.gradingY 0).genericConst =
      -(D.filling.M * D.filling.deltaE : D.E)⁻¹ := by
    have hj_ne_zero : (WeilData.j : D.E) ≠ 0 := WeilData.j_ne_zero
    simp [gradingY, filling, AdmissibleData.LevelPrimes.M, field]
  exact D.filling_fits.rieszMap_besselPeriodOn_eq_poincareMap_comp
    (h_dim := inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0))))
    (D.latticeScale 0) (fun v ↦ (D.besselSystemWithAverage v).2) hj_genericConst

/-- The error used to span the good target is the larger of the near-isometry error and the
excess of the second-moment factor over one. -/
def poincareSpanningError : ℝ :=
  BesselSeriesData.spanningError D.b

/-- The near-isometry contribution makes the spreading error positive. -/
lemma poincareSpanningError_pos : 0 < D.poincareSpanningError := by
  have hb : 0 < D.b := HasLogBound.pos D
  have h : 0 < BesselSeriesData.nearIsometryError D.b :=
    (inv_pos.2 (pow_pos hb 4)).trans_le (BesselSeriesData.inv_pow_four_le_nearIsometryError D.b hb)
  exact h.trans_le (le_max_left ..)

/-- The filling bound gives `D.poincareSpanningError < 1 / 16`. -/
lemma poincareSpanningError_lt_one_div_sixteen : D.poincareSpanningError < 1 / 16 := by
  have hb : 1000 ≤ D.b := D.filling.thousand_le_b
  calc
    _ ≤ 6 / D.b ^ 4 := BesselSeriesData.spanningError_le D.b hb
    _ ≤ 6 / (1000 : ℝ) ^ 4 := by gcongr
    _ < _ := by norm_num

/-- The forms of principal level on the definite space `D.spaceW D.m`, where the level is free, have
dimension `#Ḡ · mass_r` times the product over the infinite places of the formal degrees of the
parameter `D.paramW v` for the definite signs. Here `Ḡ = D.chosenGL` and `mass_r = mass D.E D.r`. -/
lemma finrank_principalForm_spaceW :
    (Module.finrank ℂ (D.PrincipalForm (D.spaceW D.m)) : ℝ) =
      Nat.card D.chosenGL * mass D.E D.r * ∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree := by
  have h := (D.spaceW D.m).finrank_levelSpace_eq_mass_mul_formalDegree
    (Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW) D.chosenLevel
    (D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound)
  simpa only [relIndex_levelOf, Subgroup.index_bot, card_rowIndex] using h

/-- At the two chosen primes, the sum of the discarded fractions is less than one. -/
private lemma sum_goodTupleDiscardedFraction_lt_one :
    goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 0) +
      goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 1) < 1 := by
  have h_b : 1000 ≤ D.b := D.le_of_hasLogBound
  have h_bsmall : (D.b ^ 8)⁻¹ < 1 := by grw [← h_b]; norm_num
  have h_loss (i : Fin 2) :
      AutomorphicForm.goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp)
        (D.levelPrime i) ≤ (D.b ^ 8)⁻¹ / 2 := by
    let r := Fintype.card D.RowIndex
    let decayScale : ℝ := 2 * r * (2 * (r * Real.log (D.levelPrime i)) + 1)
    have h_log : 0 ≤ Real.log (D.levelPrime i) :=
      Real.log_nonneg (by exact_mod_cast (D.levelPrime_prime i).one_le)
    have hr : 0 < (r : ℝ) := by exact_mod_cast Fintype.card_pos (α := D.RowIndex)
    have h_scale : 0 < decayScale :=
      mul_pos (mul_pos (by norm_num) hr)
        (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (mul_nonneg hr.le h_log)) zero_lt_one)
    have h_decay : decayScale * (9 * D.logB) ≤ D.f := D.le_of_hasLogBound
    have h_decayExponent : 9 * D.logB ≤ (D.f : ℝ) / decayScale :=
      (le_div_iff₀ h_scale).2 (by rwa [mul_comm])
    rw [AutomorphicForm.goodTupleDiscardedFraction.eq_def]
    calc
      _ ≤ D.f * ((1 + P.q₂ D.towerExp + 2 * r : ℝ) / D.levelPrime i) +
          Real.exp (-(9 * D.logB)) :=
        add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg h_decayExponent))
      _ ≤ _ := D.le_of_hasLogBound
  linarith only [h_loss 0, h_loss 1, h_bsmall]

/-- The target has dimension at least `(1 - loss 0 - loss 1) * Nat.card D.chosenGL *
D.filling.besselDegree * mass D.E D.r`, where `loss i` bounds the fraction discarded at
the chosen prime `D.levelPrime i`. -/
lemma one_sub_goodTupleDiscardedFractions_mul_card_mul_besselDegree_mul_mass_le_targetDim :
    (1 - goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 0) -
      goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 1)) *
        (Nat.card D.chosenGL : ℝ) * D.filling.besselDegree * mass D.E D.r ≤ D.targetDim := by
  classical
  have h_card : Fintype.card D.RowIndex ≤ 2 * D.n D.m := D.nat_le_of_hasLogBound
  have h_rank₄ : Fintype.card D.RowIndex ≤ 4 * D.n D.m := h_card.trans (by omega)
  have h_rank (i : Fin 2) : (2 * Fintype.card D.RowIndex) ^ 2 < D.levelPrime i :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank₄) 2).trans_lt D.nat_lt_of_hasLogBound
  have h_bound := AutomorphicForm.le_finrank_goodTupleFamilies_rowStage
    (P := P) (s := D.towerExp) (n := D.RowIndex) (a := D.piM) (p := D.levelPrime)
    (r := D.r) (k := D.k) (t := D.t) (B := D.halfGap) (j := D.m)
    (number := D.basisNumber) (weight := D.weight) (q₂ := P.q₂ D.towerExp)
    D.levelPrime_isSplitPrimeProductNorm h_rank D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (fun v ↦ (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v))
    (fun v ↦ (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight D.m v))
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (D.spaceW D.m) D.instIsStdERowIndexSpaceWM D.nat_lt_of_hasLogBound D.sum_goodTupleDiscardedFraction_lt_one
  change (1 - goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 0) -
      goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 1)) *
        (finrank ℂ (D.PrincipalForm (D.spaceW D.m)) : ℝ) ≤
      (finrank ℂ ((D.principalRep (D.spaceW D.m)).asAlgebraHom D.e₀).range : ℝ) at h_bound
  have h_dim : D.targetDim =
      finrank ℂ ((D.principalRep (D.spaceW D.m)).asAlgebraHom D.e₀).range :=
    D.targetDim_eq_finrank_goodForm_spaceW ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
  rw [← h_dim, D.finrank_principalForm_spaceW, D.prod_formalDegree_paramW_eq_filling_besselDegree,
    mul_right_comm (Nat.card D.chosenGL : ℝ) (mass D.E D.r) D.filling.besselDegree] at h_bound
  simpa only [mul_assoc] using h_bound

/-- The good target forms have nonzero dimension since the dimension retained by the two
projectors at the chosen primes is positive. -/
lemma finrank_targetForm_ne_zero : finrank ℂ D.TargetForm ≠ 0 := by
  have h_fraction : 0 < 1 - goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 0) -
      goodTupleDiscardedFraction D.f (Fintype.card D.RowIndex) (P.q₂ D.towerExp) (D.levelPrime 1) := by
    linarith only [D.sum_goodTupleDiscardedFraction_lt_one]
  have h_card : 0 < (Nat.card D.chosenGL : ℝ) := Nat.cast_pos.2 Nat.card_pos
  have h_positive := mul_pos (mul_pos (mul_pos h_fraction h_card) D.filling.besselDegree_pos)
    (mass_pos D.E D.r)
  exact (Nat.cast_pos.1 (h_positive.trans_le D.one_sub_goodTupleDiscardedFractions_mul_card_mul_besselDegree_mul_mass_le_targetDim)).ne'

open MeasureTheory Matrix Finset Fintype Filling BesselSeriesData RealPlace DiscreteSeries Norms.L2Operator CStarRing in
/-- The Bessel functions of the filling data satisfy the local bounds at every infinite place. -/
lemma filling_hasBesselLocalBounds : D.filling.HasBesselLocalBounds := by
  intro v
  let B := (D.besselSystemWithAverage v).1
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_abs := abs_paramWAt_le_of_liftWeight_le D.basisNumber D.k D.m (D.weight v) D.halfGap
      (3 * D.a) D.b D.r_add_one (by have := D.k_add_t_add_one_le_halfGap; omega)
      (D.liftWeight_le_two_mul_b le_rfl v) D.nat_le_of_hasLogBound
  let columns := D.liftColumnCounts v
  have h_value := besselValueParameter_spec D.shape columns
  have h_cont := (unitarySchurRep_spec (𝔰 := D.shape) h_value).2.2.1
  have h_vector := unitarySchurVector_norm (𝔰 := D.shape) h_value
  have h_card : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  have h_sizes :=
    Floors.RealPlaceSizes.of_rank_bounds D.shape (b := D.b) D.le_of_hasLogBound
      (by rw [h_card]; exact D.nat_lt_of_hasLogBound)
      (h_card.ge.trans' D.nat_le_of_hasLogBound) D.nat_le_of_hasLogBound D.le_of_hasLogBound
  have h_r : D.shape.r = D.r := D.card_rowIndex
  refine BesselSystem.hasLocalBounds_cutBesselLocalCorrelation_of_average
    (D.besselSystemWithAverage v).2 h_cont h_vector h_gap (fun i ↦ ?_) rfl
    (D.isDiscreteSeriesBessel_filling_besselSystem v).deg_eq
    ⟨B.isCutPair, h_sizes, B.irreducible⟩ D.le_of_hasLogBound
    (by rw [h_r]; exact D.le_of_hasLogBound) D.le_of_hasLogBound D.nat_le_of_hasLogBound
  exact (by exact_mod_cast h_abs i : |(l i : ℝ)| ≤ ↑(3 * D.a : ℕ)).trans D.le_of_hasLogBound

/-- The good central projection of the scaled Poincaré map is a near-isometry. -/
lemma isNearIsometry_projectedScaledPoincare :
    IsNearIsometry
      (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) ∘ₗ D.filling_fits.scaledPoincare)
      D.poincareSpanningError := by
  let ρ := D.principalRep (D.spaceY 0)
  let pr₀ := ρ.asAlgebraHom D.e₀
  let scaledPoincare : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.scaledPoincare
  have h_map : IsNearIsometry (pr₀ ∘ₗ scaledPoincare) (BesselSeriesData.nearIsometryError D.b) := by
    let ρ_level : Representation ℂ D.filling.ResidueGL (D.PrincipalForm (D.spaceY 0)) :=
      D.filling.levelRepresentation ρ
    have h_projector :
        ρ_level.asAlgebraHom (MatrixAlgebra.piTensorElem
          (D.filling.goodIdempotentAbove (P.q₂ D.towerExp))) = pr₀ :=
      D.filling.levelRepresentation_goodIdempotentAbove_eq (P.q₂ D.towerExp) ρ
    rw [← h_projector]
    have h_blocks : D.filling.HasAmplitudeBlocks ρ_level scaledPoincare :=
      D.filling_fits.hasAmplitudeBlocks_scaledPoincare
    have h_level (i : Fin 2) : D.filling.levelPrime i = D.levelPrime i := rfl
    have h_rank : Fintype.card D.shape.BesselIndex = Fintype.card D.RowIndex := rfl
    have h_b : D.filling.b = D.b := rfl
    refine h_blocks.isNearIsometry_goodIdempotents_comp (V := D.PrincipalForm (D.spaceY 0))
      (fun s x y ↦ Space.inner_formRep ..) (P.q₂ D.towerExp) (9 * D.logB)
      (by rw [h_rank]; exact D.nat_lt_of_hasLogBound) ?_ ?_ ?_ ?_
    · intro i
      rw [h_rank, h_level]
      exact D.nat_lt_of_hasLogBound
    · intro i
      rw [h_rank, h_level]
      exact D.le_of_hasLogBound
    · intro i
      rw [h_rank, h_level]
      exact D.le_of_hasLogBound
    · intro i
      rw [h_rank, h_level, h_b]
      exact D.le_of_hasLogBound
  exact h_map.mono (le_max_left ..)

/-- The source coordinate map and the two nonzero normalizations preserve the image of the
ramified source under each translated projection. -/
lemma map_scaledPoincare_eq_range_projectedPoincareAt (scale : ℂˣ) (s : D.chosenGL) :
    (D.RamifiedSourceForm.map (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap).map
        (translatedProjectedMap (D.principalRep (D.spaceY 0)) D.e₀ D.filling_fits.scaledPoincare s) =
      (D.projectedPoincareAt D.poincarePeriodInputs.1 D.poincarePeriodInputs.2 scale s).range := by
  rw [D.range_projectedPoincareAt]
  have h_scale : (D.filling.poincareScale : ℂ) ≠ 0 := mod_cast D.filling.poincareScale_pos.ne'
  have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  let coords : D.SourceForm →ₗ[ℂ] _ :=
    (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap
  let translate : D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] _ :=
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep (D.spaceY 0) s
  let series : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.poincareMap
  let a : ℂ := D.filling.poincareScale
  have h_scaled : D.filling_fits.scaledPoincare = a • series := rfl
  have h_coords : (translate ∘ₗ series) ∘ₗ coords = translate ∘ₗ D.poincare := by
    rw [D.poincare_eq_poincareMap_comp]
    rfl
  change (D.RamifiedSourceForm.map coords).map (translate ∘ₗ D.filling_fits.scaledPoincare) = _
  rw [h_scaled, LinearMap.comp_smul, ← Submodule.map_comp, LinearMap.smul_comp, h_coords,
    Submodule.map_smul _ _ _ h_scale]
  have h_period : D.poincare = D.poincareAt D.poincarePeriodInputs.1 D.poincarePeriodInputs.2 := rfl
  simp only [h_period, goodProjTranslate, translate, LinearMap.smul_comp,
    Submodule.map_smul _ _ _ h_card, LinearMap.comp_assoc]

end AdmissibleData

end
