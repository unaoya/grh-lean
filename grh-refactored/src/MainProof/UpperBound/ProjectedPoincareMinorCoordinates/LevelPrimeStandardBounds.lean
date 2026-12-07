module

import AutomorphicTheory.ThetaLift.UpperRow.DirectDatumLevelInvariance

import MainProof.Data.ChosenPlaces
public import MainProof.Data.ThetaLifts
import MainProof.Data.PrimeLosses
public import MainProof.Data.LevelsAndForms
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.GluedChain
public import AutomorphicTheory.AutomorphicForm.General.LocalSourceModule
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.Scales
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.PrimeLosses
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule
public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaLift.UpperRow.RamifiedLiftVanishing
public import AutomorphicTheory.ThetaLift.Chains.TranslationVanishing
public import AutomorphicTheory.ThetaLift.UpperRow.DiagonalCharacterNorm
public import AutomorphicTheory.ThetaLift.UpperRow.LiftsAtLevelPrime
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeLiftValuation
public import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.ValuationAtLevel
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LiftInputs
public import AutomorphicTheory.AutomorphicForm.General.GaugeLatticeSum
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts
public import AutomorphicTheory.ThetaLift.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Divisibility.RestrictedChainValuation
public import AutomorphicTheory.ThetaLift.Kernels.SplitHecke
public import AutomorphicTheory.ThetaLift.UpperRow.HeckeTransfer
public import Representations.SchurModule.YoungDiagram.General.SourceBoxCounts
public import AutomorphicTheory.ThetaLift.Divisibility.NeighborLiftValuation
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes
public import Representations.SchurModule.YoungDiagram.Sizes.MarkedDiagramCounts
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
public import AutomorphicTheory.ThetaLift.Divisibility.PrimeLossTotals
public import Foundations.Analysis.General.Analysis.HarmonicSums
public import MainProof.Data.HermitianSpaces
public import AutomorphicTheory.ThetaLift.Divisibility.OrdinaryPrimeChainGauge
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeLiftLoss

/-! # Gauge bound for the lift at the split level prime -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaFunction

@[expose] public section

open Selmer

open Module Finset Submodule Real Matrix GeneralLinearGroup

namespace AdmissibleData

/-- The embeddings using the first weight of a glued pair at a place above `N`. -/
abbrev usesFirstGluedWeight {P : Parameters} (D : AdmissibleData P) (ι : PadicPlace D.N) (τ : D.Φ) : Prop :=
  let : PadicPlace D.N := ι
  star (inducedPlace τ) ∈ D.piNPlaces

/-- The level prime lies above the cutoff for small nonsplit primes. -/
lemma levelPrime_notMem_smallNonsplitPrimes {P : Parameters} (D : AdmissibleData P) :
    D.N ∉ D.smallNonsplitPrimes := by
  intro h
  exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
    (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h).1

section DirectChain

open IsSplitLevel SemilocalField

variable {P : Parameters} {D : AdmissibleData P}
  [PadicPlace D.N] [IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N]

private noncomputable abbrev directLiftAtLevel
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (x : D.Translations) (j : ℕ) :=
  (D.liftKernel ϑ j).lift ∘ₗ LinearMap.applyₗ (D.translateDatum x j) ∘ₗ D.schrodingerOpAtN ϑ j

/-- The direct lift uses the translated Schrödinger operator in the basis at the level points. -/
private lemma directLiftAtLevel_eq_liftAtSplitPlaces
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (x : D.Translations) (j : ℕ) :
    directLiftAtLevel ϑ x j =
      (D.liftKernel ϑ j).liftAtSplitPlaces (S := P.conjugateInducedPlaces D.towerExp D.N) (N := D.N)
        (D.diagPointN j) (D.diagPointN (j + 1)) (D.translateDatum x j) := by
  simp only [directLiftAtLevel, ThetaLift.Kernel.liftAtSplitPlaces, AdmissibleData.schrodingerOpAtN,
    AdmissibleData.diagPointN, AdmissibleData.diagPoint]

private noncomputable abbrev gluedVacuumPairAtLevel (x : D.Translations) (i : ℕ) :=
  ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N i
    (TensorProduct.tmul ℂ
      ((D.homX (2 * i)).vacuumProjFinPart D.piNPlaces (D.translateDatum x (2 * i)))
      ((D.homX (2 * i + 1)).vacuumProjFinPart D.piNPlaces (D.translateDatum x (2 * i + 1))))

/-- The ramified source lies in the scalar difference space in the basis at the level point. -/
private lemma ramifiedSource_mem_scalarDifferenceVectors (φ : D.RamifiedSourceForm) :
    φ.val.val ∈ IsSplitLevel.scalarDifferenceVectors (D.formRepAtN 0) := by
  have h_mod := D.N_modEq_one_conductor
  have h_ram := D.ramifiedSourceForm_eq_iInf_ker.le φ.prop
  have h_sum (w : D.piNPlaces) :
      (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ.val = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).1 h_ram w)
  exact IsSplitLevel.mem_scalarDifferenceVectors_of_cyclicMeanZero
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star) (D.diagPointN 0)
    D.scalingGenerator D.cast_N_sub_one_ne_zero
    (fun u ↦ (D.isScalingAt_scalingGenerator u).1)
    (fun u ↦ (D.isScalingAt_scalingGenerator u).2)
    φ.val D.centralRep_scalingGenerator_pow_eq_one h_sum

omit [PadicPlace D.N] [IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N] in
private lemma liftKernel_ω_rankTwist (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) :
    (D.liftKernel ϑ j).ω = pairWeilFinite (stdSpace D.E (D.X j)) (stdSpace D.E (D.X (j + 1)))
      (Weil.rankTwist (D.chainChar ϑ (j + 1)) (D.X j))
      (Weil.rankTwist (D.chainChar ϑ (j + 1)) (D.X (j + 1))) :=
  liftKernel_ω (D := D) ϑ j

/-- The direct lifts satisfy the split-level Up commutation law. -/
private lemma directLiftAtLevel_law
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (x : D.Translations) (j : ℕ) :
    IsSplitLevel.LiftLaw (D.formRepAtN j) (D.formRepAtN (j + 1)) (directLiftAtLevel ϑ x j)
      (D.upCommutationFactor ϑ j : ℂ) := by
  have h_split_law :=
    (D.liftKernel ϑ j).liftLaw_liftAtSplitPlaces (liftKernel_ω_rankTwist ϑ j)
      (D.diagPointN j) (D.diagPointN (j + 1)) (D.translateDatum x j)
      (fun a ↦ by
        rw [D.detCharAt_spaceChar_rankTwist_eq_liftCharAtN ϑ]
        exact D.detCharAt_chainChar_inclGL_eq_one ϑ j (D.n (j + 1)) a)
      (fun b ↦ by
        rw [D.detCharAt_spaceChar_rankTwist_eq_liftCharAtN ϑ]
        exact D.detCharAt_chainChar_inclGL_eq_one ϑ j (D.n j) b)
  simpa only [directLiftAtLevel_eq_liftAtSplitPlaces, D.formRepAtN_def, D.upCommutationFactor_def,
    D.detCharAt_spaceChar_rankTwist_eq_liftCharAtN ϑ] using h_split_law

/-- Lifting the glued pair gives the two direct lifts with the gluing factor. -/
private lemma liftInPairs_gluedVacuumPairAtLevel
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (x : D.Translations) (i : ℕ) :
    TensorChain.liftInPairs (fun j ↦ (D.liftKernel ϑ j).lift) i (gluedVacuumPairAtLevel x i) =
      IsSplitLevel.gluedLift (fun j ↦ D.formRepAtN j) (directLiftAtLevel ϑ x)
        (fun i ↦ (D.gluedFactor ϑ i : ℂ)) i := by
  classical
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator D.N_modEq_one_conductor D.piN_mul_star
  have h_factor :
      Seesaw.gluedDoubleLiftFactor (N := D.N) (P.conjugateInducedPlaces D.towerExp D.N)
        D.piNPlaces (D.InitIndex (2 * i)) (D.InitIndex (2 * i + 2))
        (Fintype.card (D.X (2 * i + 1)))
        (Weil.rankTwist (D.chainChar ϑ (2 * i + 1)) (D.X (2 * i + 1)))
        (Weil.rankTwist (D.chainChar ϑ (2 * i + 2)) (D.X (2 * i + 1))) =
        D.gluedFactor ϑ i := by
    simp only [Seesaw.gluedDoubleLiftFactor, D.gluedFactor_def,
      D.detCharAt_spaceChar_rankTwist_eq_liftCharAtN ϑ]
  have h_pair :=
    Seesaw.liftInPairs_doubleLiftGluingAt (P := P.conjugateInducedPlaces D.towerExp D.N) (D.liftKernel ϑ) h_split i
      (liftKernel_ω_rankTwist ϑ (2 * i)) (liftKernel_ω_rankTwist ϑ (2 * i + 1))
      (D.translateDatum x (2 * i)) (D.translateDatum x (2 * i + 1))
  simp only [h_factor] at h_pair
  simp only [gluedVacuumPairAtLevel, gluedLift, directLiftAtLevel_eq_liftAtSplitPlaces, D.formRepAtN_ρ_apply]
  with_reducible exact h_pair

end DirectChain

open IsSplitLevel SemilocalField in
/-- A translated vacuum tensor at an allowed translation gives the direct chain
on the Up transform of the ramified source form. -/
private lemma pairedTensorLift_gluedScaledVacuumTensor_eq_directChain {P : Parameters} {D : AdmissibleData P}
    [PadicPlace D.N] [IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N]
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {x : D.Translations}
    (h_translation : x ∈ Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)))
    (φ : D.RamifiedSourceForm) :
    pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ.val
        (ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
          (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
          (P.vacuumScale D.towerExp) (D.ϱ + 1) x) =
      IsSplitLevel.gluedDoubleLiftChainFactor
          (P.conjugateInducedPlaces D.towerExp D.N) D.N D.X
          (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ)) (D.ϱ + 1) •
        chain (D.liftKernel ϑ) (fun j ↦ D.schrodingerOpAtN ϑ j (IsSplitLevel.directDatum (N := D.N)) (D.translateDatum x j))
        (2 * (D.ϱ + 1)) ((IsSplitLevel.upOperator (N := D.N) (D.formRepAtN 0) ^ (D.ϱ + 1)) φ.val) := by
  classical
  have h_transport := ThetaLift.pairedTensorLift_pure_eq_smul_directChain
    (E := D.E) (I := D.InitIndex) (S := fun j ↦ (D.homX j).finitePart)
    (κ := D.liftColumnCounts) (e := D.lastEntry) (K := D.levelX)
    (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N) (D.liftKernel ϑ)
    (fun j ↦ (D.formRepAtN j).ρ) (directLiftAtLevel ϑ x) (gluedVacuumPairAtLevel x)
    (fun j ↦ D.schrodingerOpAtN ϑ j (IsSplitLevel.directDatum (N := D.N)) (D.translateDatum x j))
    (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ))
    (D.ϱ + 1) (φ := φ.val.val) (directLiftAtLevel_law ϑ x)
    (liftInPairs_gluedVacuumPairAtLevel ϑ x) (fun _ ↦ rfl) (ramifiedSource_mem_scalarDifferenceVectors φ)
  have h_vacuum (j : ℕ) := D.vacuumProjFinPart_translateDatum ϑ
    h_translation j
  rw [← h_transport]
  simp only [gluedVacuumPairAtLevel, h_vacuum]
  rfl

open IsSplitLevel in
/-- The direct datum at the level points commutes with the action of the two levels. -/
private lemma omega_directDatumAtLevel {P : Parameters} {D : AdmissibleData P}
    [PadicPlace D.N] [IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N]
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (x : D.Translations) (j : ℕ)
    (a : D.levelX j) (b : D.levelX (j + 1)) :
    (D.liftKernel ϑ j).ω (a.val, b.val)
      (D.schrodingerOpAtN ϑ j (directDatum (N := D.N)) (D.translateDatum x j)) =
      D.schrodingerOpAtN ϑ j (directDatum (N := D.N))
        ((D.liftKernel ϑ j).ω (a.val, b.val) (D.translateDatum x j)) := by
  have h_ω := liftKernel_ω (D := D) ϑ j
  have ha := D.atPlaces_conj_mem_mirabolic a
  have hb := D.atPlaces_conj_mem_mirabolic b
  simp only [schrodingerOpAtN, IsSplitLevel.levelDiagonalPoint]
  with_reducible
    exact (D.liftKernel ϑ j).omega_translatedSchrodingerOp_directDatum_of_levels
      (n := D.InitIndex j) (m := D.InitIndex (j + 1))
      (S := P.conjugateInducedPlaces D.towerExp D.N) (N := D.N) h_ω
      (IsSplitLevel.diagN (P := P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex j) D.piNPlaces)
      (IsSplitLevel.diagN (P := P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex (j + 1)) D.piNPlaces)
      a b ha hb (D.translateDatum x j)

open IsSplitLevel in
/-- The residue denominator bounds the gauge cost of a direct lift at the level points. -/
private lemma directDatumAtLevel_mem_raises {P : Parameters} {D : AdmissibleData P}
    [PadicPlace D.N] [IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N]
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (x : D.Translations) (j : ℕ) :
    D.schrodingerOpAtN ϑ j (directDatum (N := D.N)) (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (D.diagPointN j) (D.diagPointN (j + 1))
        ((D.N : ℝ) ^ ((2 * D.f * (D.n (j + 1) * D.n j) : ℕ) : ℝ)) := by
  let δ := P.inducedBetaDifference D.towerExp D.N
  obtain ⟨hδ, hδ_mem⟩ := P.inducedBetaDifference_spec D.towerExp D.N D.N_modEq_one_conductor
  have h_translate : D.translateDatum x j =
      (D.homX j).heisenbergFinPart (x j) (ThetaLift.integralVacuumFinPart P (D.homX j)) := by
    simp only [translateDatum, ThetaLift.Seesaw.translatedScaledVacuum,
      ThetaLift.Seesaw.edgeVacuumPower, ThetaLift.integralVacuumFinPart, Parameters.intVacuum]
    rfl
  have h_raise :=
    schrodingerOpAt_directDatum_mem_raises_of_denominator_places
      (P := P) (s := D.towerExp) (p := D.N) (K := D.levelX j) (c := star (D.piMBar : ℂ))
      (L := D.InitIndex j) (N := D.InitIndex (j + 1))
      (D.hasWeight_rankTwist_source ϑ j) (D.hasWeight_rankTwist_target ϑ j) (D.isLiftWeight_columnCount j)
      (P.conjugateInducedPlaces D.towerExp D.N) δ hδ
      (by simpa [δ, Parameters.conjugateInducedPlaces] using hδ_mem)
      (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
      (x j) (D.diagPointN j) (D.diagPointN (j + 1))
  have h_cost : (D.N : ℝ) ^ ((2 * D.f * (D.n (j + 1) * D.n j) : ℕ) : ℝ) =
      (D.N : ℝ) ^ (2 * Fintype.card D.Φ * (Fintype.card (D.X (j + 1)) * Fintype.card (D.X j))) := by
    rw [rpow_natCast, D.card_X j, D.card_X (j + 1)]
  rw [schrodingerOpAtN, LinearMap.comp_apply, LinearMap.llcomp_apply, h_translate, h_cost]
  dsimp only [AdmissibleData.liftKernel]
  dsimp only at h_raise
  with_reducible exact h_raise

/-- The Up transform of a form in the pullback lattice is integral at the level point. -/
private lemma up_pow_mem_integralFormAt {P : Parameters} {D : AdmissibleData P}
    [PadicPlace D.N] [IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N]
    {φ : D.FormX 0} (hφ : φ ∈ D.UpIntegralForm) :
    (IsSplitLevel.upOperator (N := D.N) (D.formRepAtN 0) ^ (D.ϱ + 1)) φ ∈
      IntegralFormAt D.SourceForm (D.diagPointN 0) := by
  simpa only [UpIntegralForm, integralFormPreimageOfPow, Submodule.mem_comap,
    LinearMap.restrictScalars_apply] using hφ

/-- At the split level prime, the terminal paired lift is bounded by the level
prime loss at the last diagonal point. -/
theorem gaugeLe_pairedLift_atLevel {P : Parameters} {D : AdmissibleData P}
    [Fact D.N.Prime] [PadicPlace D.N]
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}
    (h_coeff : Seesaw.IsAdmissibleCoeffs
      (Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) ∩
        Seesaw.translationsSupportedOn D.X {w : FinPlace D.E | ↑(D.M * ϑ.normQ) ∈ w.asIdeal})
      ϑ.normQ 1 (ϑ.Q = ∅) bound Ψ)
    (h_glued : IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1)
      (Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
        (Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
        (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ))
    (h_free : ∀ j < D.m, ∀ g : Gf D.E (D.X j), classAut stdRatPoints (D.levelX j) g = ⊥)
    {φ : D.SourceForm} (hφ : φ.val ∈ D.UpIntegralForm) (h_ram : φ ∈ D.RamifiedSourceForm) :
    let gluedTensor := ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
      (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
      (P.vacuumScale D.towerExp) (D.ϱ + 1)
    GaugeLe (D.diagPointN D.m) (D.N ^ D.levelPrimeLoss)
      (LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm
        (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ (Ψ.sum fun x a ↦ a • gluedTensor x))) := by
  classical
  have h_split := D.N_modEq_one_conductor
  let : IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
    P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N h_split
  have h_support (x : D.Translations) (hx : x ∈ Ψ.support) :
      x ∈ Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) :=
    (h_coeff.support_subset x hx).1
  let gluedTensor := ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
    (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
    (P.vacuumScale D.towerExp) (D.ϱ + 1)
  let terminal : D.FormX D.m :=
    LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm
      (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ (Ψ.sum fun x a ↦ a • gluedTensor x))
  let ψ₀ : D.FormX 0 := (IsSplitLevel.upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ.val
  have h_up := up_pow_mem_integralFormAt (D := D) (φ := φ.val) hφ
  let c := IsSplitLevel.gluedDoubleLiftChainFactor
    (P.conjugateInducedPlaces D.towerExp D.N) D.N D.X
    (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ)) (D.ϱ + 1)
  have h_term (x : D.Translations) (hx : x ∈ Ψ.support) :=
    pairedTensorLift_gluedScaledVacuumTensor_eq_directChain (D := D) (ϑ := ϑ)
      (h_support x hx) ⟨φ, h_ram⟩
  have h_raise (x : D.Translations) (_ : x ∈ Ψ.support) (j : ℕ) (_ : j < D.m) :=
    directDatumAtLevel_mem_raises ϑ x j
  have h_bound : GaugeLe (D.diagPointN D.m) (D.N ^ D.levelPrimeLossAt) terminal := by
    unfold levelPrimeLossAt directLiftExponentSum terminal
    refine ThetaLift.gaugeLe_pairedTensorLift_sum_of_commuting
      (n := D.X) (S := fun j ↦ (D.homX j).finitePart) (κ := D.liftColumnCounts)
      (e := D.lastEntry) (K := D.levelX) (p := D.N)
      (X := D.Translations) (m := D.m) (pairs := D.ϱ + 1) (D.liftKernel ϑ)
      D.m_eq_two_mul_varrho_add_two Ψ gluedTensor D.translateDatum
      (fun j ↦ D.schrodingerOpAtN ϑ j (IsSplitLevel.directDatum (N := D.N))) D.diagPointN
      (φ := φ.val) (ψ := ψ₀) (c := c) (cLoss := D.gluedLiftExponent)
      (r := fun j ↦ ((2 * D.f * (D.n (j + 1) * D.n j) : ℕ) : ℝ))
      ?_ h_free (isJointlyInvariant_unglued h_support h_glued)
      (fun j x _ ↦ omega_directDatumAtLevel ϑ x j)
      (fun x _ ↦ by simpa using h_coeff.integral x D.N ϑ.coprime.coprime_mul_left ιₚ)
      ?_ h_up.1 h_up.2 ?_
    · dsimp only [gluedTensor, c, ψ₀]
      with_reducible exact h_term
    · with_reducible exact h_raise
    · simpa only [c, gluedLiftExponent, rpow_natCast] using
        IsSplitLevel.norm_gluedDoubleLiftChainFactor_le_pow_sum
          (P.conjugateInducedPlaces D.towerExp D.N) D.N D.X
          (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ))
          (D.ϱ + 1) D.gluedPairLiftWeightSum (D.norm_upCommutationFactor_le_one ϑ)
          (fun i _ ↦ D.norm_gluedFactor_le_liftWeights ϑ i)
  apply h_bound.rpow_mono
  simpa only [levelPrimeLossAt, levelPrimeLoss, gluedLiftExponent, gluedPairLiftWeightSum,
    usesFirstGluedWeight] using!
    ThetaFunction.gluedAndDirectLiftLossAt_le D.m (D.ϱ + 1) D.n D.liftWeight D.usesFirstGluedWeight
      (decFirst := fun ι τ ↦ let : PadicPlace D.N := ι
        Finset.decidableMem (star (inducedPlace τ)) D.piNPlaces) (inferInstance : PadicPlace D.N)

end AdmissibleData
