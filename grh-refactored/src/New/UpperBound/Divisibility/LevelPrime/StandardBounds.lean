module

public import MainProof.Data.CompositeLift
import MainProof.Data.PrimeLosses
public import MainProof.Data.SourceScaling
public import MainProof.Data.RamificationProjection
public import MainProof.Data.GluedChain
public import AutomorphicTheory.AutomorphicForm.General.LocalSourceModule
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import New.NumberTheory.Sizes.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import New.Setting.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import New.NumberTheory.Twists.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import New.NumberTheory.Marked.MarkedPlaces
public import New.Setting.Data.CyclotomicPlaceOrder
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import MainProof.Data.PrimeLossBounds
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import New.UpperBound.Divisibility.LocalSourceModule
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
public import MainProof.Data.ColumnLiftData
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
public import MainProof.Data.LiftInputs
public import AutomorphicTheory.AutomorphicForm.General.GaugeLatticeSum
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts
public import New.LowerBound.NormalizedChainVolume.NearPairs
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
public import MainProof.Data.TargetParameter
public import AutomorphicTheory.ThetaLift.Divisibility.OrdinaryPrimeChainGauge

/-! # Gauge bound for the lift at the split level prime -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real Matrix GeneralLinearGroup

namespace New.Data

/-- The embeddings using the first weight of a glued pair at a place above `N`. -/
abbrev usesFirstGluedWeight {P : Parameters} (D : Data P) (ι : PadicPlace D.N) (τ : D.Φ) : Prop :=
  let : PadicPlace D.N := ι
  star (inducedPlace τ) ∈ D.piNPlaces

/-- The level prime lies above the cutoff for small nonsplit primes. -/
lemma levelPrime_notMem_smallNonsplitPrimes {P : Parameters} (D : Data P) :
    D.N ∉ D.smallNonsplitPrimes := by
  intro h
  exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
    (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h).1

open IsSplitLevel SemilocalField in
/-- A translated vacuum tensor at an allowed translation gives the direct chain
on the Up transform of the ramified source form. -/
private lemma pairedTensorLift_gluedScaledVacuumTensor_eq_directChain {P : Parameters} {D : Data P}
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
  let lift (j : ℕ) := (D.liftKernel ϑ j).liftAtSplitPlaces (S := P.conjugateInducedPlaces D.towerExp D.N) (N := D.N)
    (D.diagPointN j) (D.diagPointN (j + 1)) (D.translateDatum x j)
  let glued (i : ℕ) := ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N i
    (TensorProduct.tmul ℂ
      ((D.homX (2 * i)).vacuumProjFinPart D.piNPlaces (D.translateDatum x (2 * i)))
      ((D.homX (2 * i + 1)).vacuumProjFinPart D.piNPlaces (D.translateDatum x (2 * i + 1))))
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_ram := D.ramifiedSourceForm_eq_iInf_ker.le φ.prop
  have h_sum (w : D.piNPlaces) :
      (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ.val = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).1 h_ram w)
  have h_ramified : φ.val.val ∈ IsSplitLevel.scalarDifferenceVectors (D.formRepAtN 0) :=
    IsSplitLevel.mem_scalarDifferenceVectors_of_cyclicMeanZero
      (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star) (D.diagPointN 0)
      D.scalingGenerator D.cast_N_sub_one_ne_zero
      (fun u ↦ (D.isScalingAt_scalingGenerator u).1)
      (fun u ↦ (D.isScalingAt_scalingGenerator u).2)
      φ.val D.centralRep_scalingGenerator_pow_eq_one h_sum
  have h_even (i : ℕ) : Even (Fintype.card (D.X i)) := by
    rw [card_X]
    exact columnStageRank_even D.k_even D.t_odd i
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_law (j : ℕ) :
      IsSplitLevel.LiftLaw (D.formRepAtN j) (D.formRepAtN (j + 1)) (lift j)
        (D.upCommutationFactor ϑ j : ℂ) := by
    have h_space (i : ℕ) := Weil.Exchange.spaceChar_rankTwist
      (ν := D.liftChar (ϑ.pow (j + 1)) (j + 1)) (h_even i).two_dvd
    have h_split_law :=
      (D.liftKernel ϑ j).liftLaw_liftAtSplitPlaces (liftKernel_ω (D := D) ϑ j)
        (D.diagPointN j) (D.diagPointN (j + 1)) (D.translateDatum x j)
        (fun a ↦ by simpa only [↓h_space, ↓card_X] using
          D.detCharAt_chainChar_inclGL_eq_one ϑ j (D.n (j + 1)) a)
        (fun b ↦ by simpa only [↓h_space, ↓card_X] using
          D.detCharAt_chainChar_inclGL_eq_one ϑ j (D.n j) b)
    simp only [lift, ↓h_space, ↓card_X, upCommutationFactor, liftCharAtN, formRepAtN, conjEmbedGL,
      chainChar, ThetaLift.chainChar, liftChar] at h_split_law ⊢
    with_reducible exact h_split_law
  have h_glued (i : ℕ) :
      TensorChain.liftInPairs (fun j ↦ (D.liftKernel ϑ j).lift) i (glued i) =
        IsSplitLevel.gluedLift (fun j ↦ D.formRepAtN j) lift
          (fun i ↦ (D.gluedFactor ϑ i : ℂ)) i := by
    have h_space (ν : AutChar D.E) := Weil.Exchange.spaceChar_rankTwist
      (ν := ν) (h_even (2 * i + 1)).two_dvd
    have h_pair :=
      Seesaw.liftInPairs_doubleLiftGluingAt (P := P.conjugateInducedPlaces D.towerExp D.N) (D.liftKernel ϑ) h_split i
        (liftKernel_ω (D := D) ϑ (2 * i)) (liftKernel_ω (D := D) ϑ (2 * i + 1))
        (D.translateDatum x (2 * i)) (D.translateDatum x (2 * i + 1))
    simp only [glued, gluedLift, lift, diagPointN, Seesaw.gluedDoubleLiftFactor,
      gluedFactor, IsSplitLevel.gluedFactor, liftCharAtN,
      formRepAtN, conjEmbedGL, ↓h_space, ↓card_X, MonoidHom.comp_apply, chainChar,
      ThetaLift.chainChar, liftChar, piNPlaces,
      homX, X, InitIndex] at h_pair ⊢
    with_reducible exact h_pair
  have h_transport := ThetaLift.pairedTensorLift_pure_eq_smul_directChain
    (E := D.E) (I := D.InitIndex) (S := fun j ↦ (D.homX j).finitePart)
    (κ := D.liftColumnCounts) (e := D.lastEntry) (K := D.levelX)
    (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N) (D.liftKernel ϑ)
    (fun j ↦ (D.formRepAtN j).ρ) lift glued
    (fun j ↦ D.schrodingerOpAtN ϑ j (IsSplitLevel.directDatum (N := D.N)) (D.translateDatum x j))
    (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ))
    (D.ϱ + 1) (φ := φ.val.val) h_law h_glued (fun _ ↦ rfl) h_ramified
  have h_vacuum (j : ℕ) := D.vacuumProjFinPart_translateDatum ϑ
    h_translation j
  rw [← h_transport]
  simp only [glued, h_vacuum]
  rfl

/-- At the split level prime, the terminal paired lift is bounded by the level
prime loss at the last diagonal point. -/
theorem gaugeLe_pairedLift_atLevel {P : Parameters} {D : Data P}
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
    {φ : D.SourceForm} (hφ : φ ∈ D.localSourceModule D.N) (h_ram : φ ∈ D.RamifiedSourceForm) :
    let gluedTensor := ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
      (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
      (P.vacuumScale D.towerExp) (D.ϱ + 1)
    GaugeLe (D.diagPointN D.m) (D.N ^ D.levelPrimeLoss)
      (LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm
        (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ (Ψ.sum fun x a ↦ a • gluedTensor x))) := by
  classical
  let weight (j : ℕ) := D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)
  let h_a (j : ℕ) := ((weight j).hasWeight_rankTwist (n := D.X j)).of_weight_eq
    (by grind [lastEntry, lastWeightEntryAt, card_X] :
      (fun τ : D.Φ ↦ (Fintype.card (D.X j) / 2 : ℕ) - D.liftWeight (j + 1) τ : D.Φ → ℤ) =
        D.lastEntry (j + 1))
  let h_b (j : ℕ) := (weight j).hasWeight_rankTwist (n := D.X (j + 1))
  have h_split := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  let : IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
    P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N h_split
  let diag := D.diagPointN
  have h_support (x : D.Translations) (hx : x ∈ Ψ.support) :
      x ∈ Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) :=
    (h_coeff.support_subset x hx).1
  have h_mem := D.levelPrime_notMem_smallNonsplitPrimes
  simp only [localSourceModule, localSourceModuleAt, h_mem, ↓reduceDIte] at hφ
  let gluedTensor := ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
    (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
    (P.vacuumScale D.towerExp) (D.ϱ + 1)
  let terminal : D.FormX D.m :=
    LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm
      (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ (Ψ.sum fun x a ↦ a • gluedTensor x))
  let ψ₀ : D.FormX 0 := (IsSplitLevel.upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ
  obtain ⟨h_source, h_integral⟩ : ψ₀ ∈ D.SourceForm ∧ GaugeLe (diag 0) 1 ψ₀ := hφ
  let c := IsSplitLevel.gluedDoubleLiftChainFactor
    (P.conjugateInducedPlaces D.towerExp D.N) D.N D.X
    (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ)) (D.ϱ + 1)
  let δ := P.inducedBetaDifference D.towerExp D.N
  obtain ⟨hδ, hδ_mem⟩ := P.inducedBetaDifference_spec D.towerExp D.N h_split
  have h_bound : GaugeLe (diag D.m) (D.N ^ D.levelPrimeLossAt) terminal := by
    unfold levelPrimeLossAt directLiftExponentSum terminal
    refine ThetaLift.gaugeLe_pairedTensorLift_sum_of_commuting (D.liftKernel ϑ)
      D.m_eq_two_mul_varrho_add_two Ψ
      gluedTensor
      D.translateDatum (fun j ↦ D.schrodingerOpAtN ϑ j IsSplitLevel.directDatum) diag
      (φ := φ.val) (ψ := ψ₀) (c := c) (cLoss := D.gluedLiftExponent)
      (r := fun j ↦ ((2 * D.f * (D.n (j + 1) * D.n j) : ℕ) : ℝ))
      (fun x hx ↦ pairedTensorLift_gluedScaledVacuumTensor_eq_directChain (h_support x hx) ⟨φ, h_ram⟩)
      h_free
      (isJointlyInvariant_unglued h_support h_glued)
      (fun j x _ a b ↦ by
        have h_ω := liftKernel_ω (D := D) ϑ j
        have ha_level : a.val ∈ stdLevel D.E (D.X j) := IsLevel.le (K := D.levelX j) a.2
        have hb_level : b.val ∈ stdLevel D.E (D.X (j + 1)) := IsLevel.le (K := D.levelX (j + 1)) b.2
        have ha := D.atPlaces_conj_mem_mirabolic a
        have hb := D.atPlaces_conj_mem_mirabolic b
        simp only [diagPointN, diagPoint, IsSplitLevel.levelDiagonalPoint] at ha hb
        simp only [schrodingerOpAtN, ThetaLift.Kernel.translatedSchrodingerOpAt,
          LinearMap.comp_apply, LinearMap.llcomp_apply, IsSplitLevel.levelDiagonalPoint]
        with_reducible
          exact (D.liftKernel ϑ j).omega_schrodingerOp_directDatum_of_conj_mem_mirabolic
            (n := D.InitIndex j) (m := D.InitIndex (j + 1))
            (κ := D.liftColumnCounts) (e := D.lastEntry j) (e' := D.lastEntry (j + 1))
            (J := D.levelX j) (S := P.conjugateInducedPlaces D.towerExp D.N) (N := D.N)
            (a := a.val) (b := b.val) h_ω
            (IsSplitLevel.diagN (P := P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex j) D.piNPlaces)
            (IsSplitLevel.diagN (P := P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex (j + 1)) D.piNPlaces)
            ha_level hb_level ha hb (D.translateDatum x j))
      (fun x _ ↦ by simpa using h_coeff.integral x D.N ϑ.coprime.coprime_mul_left ιₚ)
      (fun x _ j _ ↦ by
        rw [schrodingerOpAtN, LinearMap.comp_apply, LinearMap.llcomp_apply]
        simpa only [rpow_natCast, card_X] using!
          schrodingerOpAt_directDatum_mem_raises_of_denominator_places
            (P := P) (s := D.towerExp) (p := D.N) (K := D.levelX j) (c := star (D.piMBar : ℂ))
            (h_a j) (h_b j) (D.isLiftWeight_columnCount j)
            (P.conjugateInducedPlaces D.towerExp D.N) δ hδ
            (by simpa [δ, Parameters.conjugateInducedPlaces] using hδ_mem)
            (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
            (x j) (diag j) (diag (j + 1))) h_source h_integral ?_
    simpa only [c, gluedLiftExponent, rpow_natCast] using
      IsSplitLevel.norm_gluedDoubleLiftChainFactor_le_pow_sum
        (P.conjugateInducedPlaces D.towerExp D.N) D.N D.X
        (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ))
        (D.ϱ + 1) D.gluedPairLiftWeightSum (D.norm_upCommutationFactor_le_one ϑ)
        (fun i _ ↦ D.norm_gluedFactor_le_liftWeights ϑ i)
  apply h_bound.rpow_mono
  simpa only [levelPrimeLossAt, levelPrimeLoss, gluedLiftExponent, gluedPairLiftWeightSum,
    usesFirstGluedWeight] using!
    New.gluedAndDirectLiftLossAt_le D.m (D.ϱ + 1) D.n D.liftWeight D.usesFirstGluedWeight
      (decFirst := fun ι τ ↦ let : PadicPlace D.N := ι
        Finset.decidableMem (star (inducedPlace τ)) D.piNPlaces) (inferInstance : PadicPlace D.N)

end New.Data
