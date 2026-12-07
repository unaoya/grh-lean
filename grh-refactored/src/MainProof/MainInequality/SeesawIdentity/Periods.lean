module

public import MainProof.MainInequality.SeesawIdentity.LatticeSupport
public import AutomorphicTheory.ThetaLift.Seesaw.StageCuts
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BlockPeriods
import AutomorphicTheory.ThetaLift.Seesaw.AdaptedPairInvariance
import AutomorphicTheory.ThetaLift.Seesaw.ChainPeriods
import AutomorphicTheory.ThetaLift.Weil.SeesawNormalization
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.ThetaLifts
public import MainProof.MainInequality.LiftTowerGrading
public import MainProof.Data.PoincareMap

/-! # The standard terminal pairing and invariance of the finite tensor -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

@[expose] public section

open Selmer


noncomputable section

section SeesawTheorem

open MeasureTheory Function Finset MulAction
open scoped ProbabilityTheory

namespace AdmissibleData

open Seesaw Space TensorChain

variable {P : Parameters} {D : AdmissibleData P}
/-- A step of the analytic lower chain, normalised by the index of its level. -/
abbrev seesawLowerLift (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) :=
  ThetaLift.formLiftWithLevelIndex (pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
    (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
    (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1))))
    (typeKernel (D.paramY j) (D.signsY j))
    (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1)))
    (seesawLevelY ϑ j) (datumY ϑ j)

/-- The Haar cutoff on the Bessel group at a lower stage. -/
abbrev seesawCutoff (i : ℕ) (hi : i ≤ 2 * D.ϱ + 1) : UnitaryGroups.G D.E (D.signsY i) → ENNReal :=
  chosenCutoff (Measure.haar : Measure (D.gradingY i hi).besselGroup)

private theorem isCutoff_seesawCutoff (i : ℕ) (hi : i ≤ 2 * D.ϱ + 1) :
    IsCutoff (Measure.haar : Measure (D.gradingY i hi).besselGroup) (D.seesawCutoff i hi) := by
  have : HasCutoff (Measure.haar : Measure (D.gradingY i hi).besselGroup)
      (UnitaryGroups.G D.E (D.signsY i)) := hasCutoff_of_proper
  exact isCutoff_chosenCutoff _

/-- The iterated integral of the terminal coefficient over the real variables. -/
abbrev seesawRealFactor (g : GInf D.E (D.signsY 0))
    (l : (∀ i, GInf D.E (D.signsY i)) →
      (WeylIndex (D.X (2 * D.ϱ + 2)) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) (hm : D.m = 2 * D.ϱ + 2) : ℂ :=
  iteratedCutIntegral (m := 2 * D.ϱ + 2) (update 1 0 g)
    (stdLevelIndex (D.chosenLevel (n := D.Y 0)))
    (fun i hi ↦ (D.gradingY i (Nat.le_of_lt_succ hi)).cutIntegral
      (stdLevel D.E (D.Y i)) (D.seesawCutoff i (Nat.le_of_lt_succ hi)))
    (2 * D.ϱ + 1) (Nat.lt_succ_self _) (topRestrictionCoefficient hm ∘ l)

/-- Evaluate the paired-lift tensor on representatives of the lower level classes. -/
abbrev seesawEvaluatedTensor (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :=
  ThetaLift.Seesaw.evaluatedTensorAtLevelClasses (fun j ↦ stdSpace D.E (D.X j))
    (seesawLevelY ϑ) (evaluatedDatum ϑ) (D.ϱ + 1)

private theorem seesawEvaluatedTensor_mk (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (y : ∀ i : ℕ, Gf D.E (D.Y i)) :
    seesawEvaluatedTensor ϑ (fun i ↦ ↑(y i)) = pure (evaluatedDatum ϑ y) (D.ϱ + 1) :=
  ThetaLift.Seesaw.evaluatedTensorAtLevelClasses_mk
    (fun j ↦ stdSpace D.E (D.X j)) (seesawLevelY ϑ) (evaluatedDatum ϑ)
    (evaluatedDatum_eq_of_mk_eq ϑ) (D.ϱ + 1) y

/-- The initial lower level is contained in the chosen level used by the Poincaré map. -/
theorem seesawLevelY_zero_le_chosen (D : AdmissibleData P) (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    seesawLevelY ϑ 0 ≤ D.chosenLevel :=
  (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one (H := ⊥) fun _ hg i ↦
    congrFun (Subgroup.mem_bot.1 hg) (.inl i)


/-- Integrating the last coefficient function against `star x` gives the inner product with
the restricted terminal form, multiplied by `topRestrictionCoefficient`. -/
theorem integral_mul_star_eq_topRestrictionCoefficient_mul_inner {P : Parameters} {D : AdmissibleData P}
    (M : ℕ) (hM : D.m = M)
    (t : (WeylIndex (D.X M) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ)
    (x : (D.spaceY M).Form (FormKernel.ofHC (D.paramY M) (D.signsY M)))
    {ψ : AlgForm (D.X M) D.liftColumnCounts (D.lastEntry M)}
    {F : UnitaryGroups.G D.E (D.signsY M) → ℂ}
    (hF : ∀ k : UnitaryGroups.G D.E (1 : D.InitIndex M → ℤˣ), F ((D.lastGrading hM).inclX k) =
      algFormCoeff 1 t ψ (.blockEmb (e := .refl (D.InitIndex M ⊕ Unit)) Sum.elim_one_one.symm (k, 1))) :
    ∫ g : UnitaryGroups.G D.E (D.signsY M), (F * star x.val) g ∂(D.lastGrading hM).ratBessel.quotMeasure =
      topRestrictionCoefficient hM t * inner ℂ x (restrictToFormY hM ψ) := by
  subst M
  let Y := D.lastGrading rfl
  let σ := ((Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).symm.trans Y.indexEquiv).symm.sumCongr
    (.refl Unit)
  let exponent (τ : D.Φ) := branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)
  let c : ℂ := ∏ τ : D.Φ, NumberFields.Φ τ (star (D.piN : D.E)) ^ exponent τ
  have hσ : (1 : D.X D.m → ℤˣ) ∘ σ = Sum.elim (D.signsY D.m) 1 := by
    simp [D.isStd_spaceY_last.signs_eq_one]
  have hF' := Y.forall_blockEmb_of_inclX (algFormCoeff 1 t ψ) F hσ hF
  have hf (τ : D.Φ) : NumberFields.Φ τ (star (D.piN : D.E)) ≠ 0 := by
    simpa using D.piN_coe_ne_zero
  have h_res (g : Gf D.E (D.Y D.m)) :
      c • (D.restrictToY ψ).val g = (D.branching.map (↑)).mulVec
        (ψ.val (UnitaryGroups.G.blockEmb hσ ((1, g), 1)).2) := by
    simp only [σ, Y, D.lastGrading_basis_eq, Equiv.symm_symm]
    have hσ_std : (1 : D.X D.m → ℤˣ) ∘ D.lastIndexEquiv.sumCongr (.refl Unit) =
        Sum.elim (D.signsY D.m) 1 := by
      simpa only [σ, Y, D.lastGrading_basis_eq, Equiv.symm_symm] using hσ
    let v := (D.branching.map (↑)).mulVec
      (ψ.val (UnitaryGroups.G.blockEmb hσ_std ((1, g), 1)).2)
    change c • ((∏ τ : D.Φ, NumberFields.Φ τ (star (D.piN : D.E)) ^ (-exponent τ)) • v) = v
    rw [smul_smul]
    change ((∏ τ : D.Φ, NumberFields.Φ τ (star (D.piN : D.E)) ^ exponent τ) *
      ∏ τ : D.Φ, NumberFields.Φ τ (star (D.piN : D.E)) ^ (-exponent τ)) • v = v
    rw [← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one (fun τ _ ↦ by rw [← zpow_add₀ (hf τ), add_neg_cancel, zpow_zero]),
      one_smul]
  have h_period := integral_algFormCoeff_blockEmb_eq_mul_inner D.isHCParam_paramY hσ
    D.lastGrading_branching_spans t ψ x (D.restrictToY ψ) c h_res
  change (∫ g, (F * star x.val) g ∂Y.ratBessel.quotMeasure) = _
  rw [Y.ratBessel_eq_of_empty_string]
  simp_rw [Pi.mul_apply, Pi.star_apply, hF', mul_comm (algFormCoeff 1 t ψ _)]
  simpa only [σ, Y, D.lastGrading_basis_eq, Equiv.symm_symm, topRestrictionCoefficient,
    scaledBlockPeriodCoefficient, restrictToFormY, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    c, exponent] using h_period

/-- Pairing the `2 * D.ϱ + 2` lower lifts with `x` gives `D.seesawRealFactor g l hm`
times `weightedCutSum` of the pairings of `x` with the restricted tensors
`restrictToFormY hm (pairedTensorLift … (seesawEvaluatedTensor ϑ q))`.
The initial and positive-stage cuts use the points and multiplicities of `cuts`. -/
theorem standardSeesawPairing_eq_weightedCutSum
    (t : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) (g : GInf D.E (D.signsY 0))
    (hm : D.m = 2 * D.ϱ + 2) (l : (∀ i, GInf D.E (D.signsY i)) →
      (WeylIndex (D.X (2 * D.ϱ + 2)) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (h_stage :
      ∀ (ξ : ∀ i, GInf D.E (D.signsY i))
        (φ : D.SourceForm)
        (y : ∀ i, Gf D.E (D.Y i)) (k : UnitaryGroups.G D.E (1 : D.InitIndex (2 * D.ϱ + 2) → ℤˣ)),
        unfoldStage ϑ t φ ξ y (2 * D.ϱ + 1) le_rfl (D.lastGrading hm)
            ((D.lastGrading hm).inclX k * (1, y (2 * D.ϱ + 2))) =
          algFormCoeff 1 (l ξ) (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) (D.ϱ + 1) φ)
            ((D.lastPairData D.ϱ rfl).embX k))
    (cuts : PositiveStageCuts (seesawLevelY ϑ) (2 * D.ϱ + 1))
    (h_cuts : ∀ j hj, (D.gradingY (j + 1) hj).IsIntegralBoundedOrbitCover
      (seesawLevelY ϑ (j + 1)) ϑ.Q (twistIdele ϑ) (j + 1) (cuts j hj))
    (φ : D.RamifiedSourceForm)
    (x : (D.spaceY (2 * D.ϱ + 2)).Form
      (FormKernel.ofHC (D.paramY (2 * D.ϱ + 2)) (D.signsY (2 * D.ϱ + 2)))) :
    inner ℂ x (compUpTo (seesawLowerLift ϑ) (2 * D.ϱ + 2) (D.poincareAt g t φ).val) =
      D.seesawRealFactor g l hm * weightedCutSum (fun i ↦ ↑(1 : Gf D.E (D.Y i))) (cuts.points D.chosenLevel)
        (cuts.multiplicity fun j hj ↦ D.gradingY j hj)
        (2 * D.ϱ + 2) le_rfl
        (fun q ↦ inner ℂ x (restrictToFormY hm (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ
          (seesawEvaluatedTensor ϑ q)))) := by
  let L := innerₛₗ ℂ x ∘ₗ restrictToFormY hm ∘ₗ
    pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ
  have h_top (ξ : ∀ i, GInf D.E (D.signsY i)) (y : ∀ i, Gf D.E (D.Y i)) (hy : y (2 * D.ϱ + 2) = 1) :
      (D.lastGrading hm).ratBessel.quotMeasure[
        unfoldStage ϑ t φ ξ y _ le_rfl (D.lastGrading hm) * star x.val] =
        topRestrictionCoefficient hm (l ξ) * L (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) :=
    (integral_mul_star_eq_topRestrictionCoefficient_mul_inner _ hm _ x (fun k ↦ by
      simpa only [hy, Prod.mk_one_one, mul_one] using! h_stage ξ φ y k)).trans
      (by simp [L, doubleLiftChain])
  have arrows (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) :=
    (D.paramsCorrespond_rowStep (ThetaLift.lt_liftCount_of_le_lastStage D.m_eq_two_mul_varrho_add_two hj)).isEdge_jointHarmonic.isArrow
      (S := D.spaceY j) (T := D.spaceY (j + 1))
      (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
      (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1))) (pointDatumY ϑ j).prop
  have : FiniteDimensional ℂ ((D.spaceY 0).levelFormSubmodule
      (typeKernel (D.paramY 0) (D.signsY 0)) D.chosenLevel 1) :=
    inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0)))
  refine pairing_eq_iteratedCutIntegral_mul_weightedCutSum_of_thetaLiftChain
    (Y := fun j hj ↦ D.gradingY j hj) (hm := odd_two_mul_add_one D.ϱ)
    (α := fun j ↦ D.chainChar ϑ (j + 1)) (datum := datumY ϑ) (A := D.SourceForm)
    (g₀ := g) (t := t) (φ := φ.1)
    (kernel := fun i ↦ typeKernel (D.paramY i) (D.signsY i)) (J := seesawLevelY ϑ) (H := D.chosenLevel)
    (D.seesawLevelY_zero_le_chosen ϑ) levelOf_le_stdLevel (fun _ _ ↦ rfl)
    (fun j hj ↦ (arrows j hj).1) (fun j hj ↦ (arrows j hj).2)
    (Fock.polyVector _ (D.harmonicY 0)) (pointDatumY ϑ 0).val rfl
    (fun u hu ↦ congrArg Subtype.val (liftWeilFin_pointDatumY ϑ 0 hu (one_mem _)))
    ϑ.Q (twistIdele ϑ) D.seesawCutoff D.isCutoff_seesawCutoff cuts h_cuts ?_ ?_
    (D.lastGrading hm) ⟨_, x.2.conj⟩ (topRestrictionCoefficient hm ∘ l)
    (fun q ↦ inner ℂ x (restrictToFormY hm (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ
      (seesawEvaluatedTensor ϑ q)))) ?_
  · intro ξ y hy γ
    exact (D.spansLattice_gradingY 0 _).hasBoundedOrbit_zero _
      (Grading.snd_mem_besselFin _ γ⁻¹.2) (by simpa using levelOf_le_stdLevel hy)
  · intro ξ y j hj γ z h_orbit h_term h_ne r' hr' h_graded'
    exact Grading.hasLatticeBounds_of_boundedOrbit_of_nonzero
      (D.spansLattice_gradingY (j + 1) hj) D.isSplitSquarefree_piN_principalIdele
      (valued_twistIdele_eq_one_at_piNPlaces ϑ) (map_stringMapFin_latticePlus_gradingY j hj)
      h_orbit h_ne
      (fun _ hr h_graded ↦ smul_map_stringMapFin_latticePlus_le_of_standardConstTerm_ne_zero
        ϑ j hj h_term hr h_graded hr' h_graded')
      (fun h_odd w hw h_split ↦ unfoldStage_eq_zero_of_standard_split_lattice
        t ϑ φ ξ y φ.property j hj h_odd hr' ⟨w, hw⟩ h_split)
  · intro ξ y _ hy
    rw [seesawEvaluatedTensor_mk]
    exact h_top ξ y hy

/-- The lower lift of a ramified source form equals the restriction of the paired lift
of the seesaw datum, multiplied by the terminal real factor. -/
theorem standardSeesawLowerChain_eq_smul_restrict_pairedTensorLift_seesawDatum
    (t : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) (g : GInf D.E (D.signsY 0))
    (hm : D.m = 2 * D.ϱ + 2) (l : (∀ i, GInf D.E (D.signsY i)) →
      (WeylIndex (D.X (2 * D.ϱ + 2)) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (h_stage :
      ∀ (ξ : ∀ i, GInf D.E (D.signsY i))
        (φ : D.SourceForm)
        (y : ∀ i, Gf D.E (D.Y i)) (k : UnitaryGroups.G D.E (1 : D.InitIndex (2 * D.ϱ + 2) → ℤˣ)),
        unfoldStage ϑ t φ ξ y (2 * D.ϱ + 1) le_rfl (D.lastGrading hm)
            ((D.lastGrading hm).inclX k * (1, y (2 * D.ϱ + 2))) =
          algFormCoeff 1 (l ξ) (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) (D.ϱ + 1) φ)
            ((D.lastPairData D.ϱ rfl).embX k))
    (cuts : PositiveStageCuts (seesawLevelY ϑ) (2 * D.ϱ + 1))
    (h_cuts : ∀ j hj, (D.gradingY (j + 1) hj).IsIntegralBoundedOrbitCover
      (seesawLevelY ϑ (j + 1)) ϑ.Q (twistIdele ϑ) (j + 1) (cuts j hj))
    (φ : D.RamifiedSourceForm) :
    compUpTo (seesawLowerLift ϑ) (2 * D.ϱ + 2) (D.poincareAt g t φ).val =
      D.seesawRealFactor g l hm •
        restrictToFormY hm (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ
          (ThetaLift.Seesaw.seesawDatum (fun j ↦ stdSpace D.E (D.X j)) (seesawLevelY ϑ)
            (evaluatedDatum ϑ) (D.ϱ + 1) (cuts.points D.chosenLevel)
            (cuts.multiplicity fun j hj ↦ D.gradingY j hj))) := by
  simpa only [ThetaLift.Seesaw.seesawDatum, seesawEvaluatedTensor, LinearMap.comp_apply] using
    ThetaLift.Seesaw.eq_smul_map_weightedCutSum_of_inner
      (m := 2 * (D.ϱ + 1)) (k := 2 * (D.ϱ + 1)) le_rfl
      (fun i ↦ ↑(1 : Gf D.E (D.Y i))) (cuts.points D.chosenLevel)
      (cuts.multiplicity fun j hj ↦ D.gradingY j hj) (seesawEvaluatedTensor ϑ)
      (restrictToFormY hm ∘ₗ pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ)
      (standardSeesawPairing_eq_weightedCutSum t g hm l ϑ h_stage cuts h_cuts φ)

/-- Translation at the standard levels preserves the tensor formed from the weighted cuts. -/
theorem isPairedTensorInvariant_standardSeesawDatum (hm : D.m = 2 * D.ϱ + 2)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (cuts : PositiveStageCuts (seesawLevelY ϑ) (2 * D.ϱ + 1))
    (h_cut : ∀ i (hi : i < 2 * D.ϱ + 2) (b : D.levelX i) (c : Gf D.E (D.Y i) ⧸ seesawLevelY ϑ i),
      (c ∈ cuts.points D.chosenLevel i hi ↔
        (D.gradingY i (Nat.le_of_lt_succ hi)).inclXFin b • c ∈ cuts.points D.chosenLevel i hi) ∧
      cuts.multiplicity (fun j hj ↦ D.gradingY j hj) i hi
          ((D.gradingY i (Nat.le_of_lt_succ hi)).inclXFin b • c) =
        cuts.multiplicity (fun j hj ↦ D.gradingY j hj) i hi c) :
    IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1)
      (Seesaw.seesawDatum (fun j ↦ stdSpace D.E (D.X j)) (seesawLevelY ϑ)
        (evaluatedDatum ϑ) (D.ϱ + 1) (cuts.points D.chosenLevel) (cuts.multiplicity fun j hj ↦ D.gradingY j hj)) := by
  refine isPairedTensorInvariant_seesawDatum_of_adaptedPairPoints
    (last := D.ϱ) (fun j hj ↦ D.gradingY j (by omega)) (D.lastGrading hm)
    (fun j hj ↦ D.middlePairData j hj) (D.lastPairData D.ϱ rfl)
    (fun j hj ↦ D.middlePairPoint j hj) (D.lastPairPoint D.ϱ rfl)
    (fun j hj ↦ D.middlePairPoint_isAdapted j hj)
    (D.lastPairPoint_isAdapted D.ϱ rfl)
    (fun _ _ _ ↦ rfl) (seesawLevelY ϑ) (D.liftKernel ϑ) (fun j ↦ D.chainChar ϑ (j + 1)) (pointDatumY ϑ)
    (fun _ _ ↦ rfl) (evaluatedDatum ϑ) (evaluatedDatum_eq_of_mk_eq ϑ)
    (fun y j hj ↦ by simp only [evaluatedDatum, D.doubleLiftEvalY_of_lt j hj])
    (fun y ↦ by simp only [evaluatedDatum, D.doubleLiftEvalY_of_eq D.ϱ rfl])
    (cuts.points D.chosenLevel) (cuts.multiplicity fun j hj ↦ D.gradingY j hj) h_cut

end AdmissibleData

end SeesawTheorem

end
