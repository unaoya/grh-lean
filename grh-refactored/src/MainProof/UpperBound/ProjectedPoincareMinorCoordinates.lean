module

import MainProof.Data.RowChainLift

import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtLevelPrime
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtExceptionalPrime
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtOrdinaryPrime
import MainProof.Data.FullMarkCovering
public import MainProof.Data.LevelPrimes
public import MainProof.Data.LiftColumnCounts
import MainProof.Data.GoodCentralProjection
public import MainProof.Data.RowChain

public import MainProof.Data.TargetTwistedLattice
public import MainProof.Data.TerminalBranching
public import MainProof.Data.ProjectedPoincare
public import MainProof.Data.ProjectedPoincareMaps
public import MainProof.Data.RamificationProjection
public import MainProof.Data.PrimeSumsDivisibility
public import MainProof.Data.IntegralSourceForms
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ProjectedPoincareLocalInputs
public import MainProof.Data.UpperBoundProjectedPoincare
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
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
public import MainProof.Data.TerminalResidueLevel
public import AutomorphicTheory.ThetaLift.LowerRow.GoodProjectionLifts
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ConjugateClassNorm
public import Mathlib.Algebra.Order.Chebyshev
public import AutomorphicTheory.AutomorphicForm.General.IntegralTranslateSums
public import NumberTheory.ProductFormula.PrimeColength
public import AutomorphicTheory.AutomorphicForm.General.PrimeLevelCoordinates
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength
import AutomorphicTheory.AutomorphicForm.General.LocalSourceModule
import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.ValuationAtLevel
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ExceptionalPrimesStandardBounds
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeStandardBounds
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.OrdinaryPrimeStandardBounds
public import KeyTheorems.HeckeColength.Setting.LargeDegreeBounds
public import AutomorphicTheory.AutomorphicForm.GLn.Dual
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import Foundations.LinearAlgebra.Colength
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import MainProof.Data.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import MainProof.Data.Sizes.Magnitudes
public import NumberTheory.ProductFormula.CoordinateMinors
public import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
public import NumberTheory.ProductFormula.CoordinateColength
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import AutomorphicTheory.ThetaLift.Divisibility.SourceMinorCoordinates
public import NumberTheory.ProductFormula.AugmentedCoordinates
public import NumberTheory.ProductFormula.MinorCoordinates.ExceptionalMinorCoordinates
import NumberTheory.ProductFormula.TwistedLattice.LocalMinorBounds
import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
import KeyTheorems.HeckeColength.MarkOperator
import KeyTheorems.HeckeColength.ElementaryDivisorTheorem
import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
import MainProof.Data.Size
import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
import MainProof.Data.Sizes.ScaleAndTowerBounds
import MainProof.Data.SourceFormSpace
import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
import NumberTheory.ProductFormula.ProductFormula
import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
import MainProof.Data.MarkedPlaces
import MainProof.Data.CyclotomicPlaceOrder
import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
import KeyTheorems.HeckeColength.General.HeckeEdges
import KeyTheorems.HeckeColength.SourceForms.HeckeEdgeCoordinates
import MainProof.Data.UpperBoundProjectedPoincare
import MainProof.Data.TerminalResidueLevel
import AutomorphicTheory.ThetaLift.LowerRow.GoodProjectionLifts
import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ConjugateClassNorm
import Mathlib.Algebra.Order.Chebyshev
import AutomorphicTheory.AutomorphicForm.General.IntegralTranslateSums
import AutomorphicTheory.AutomorphicForm.GLn.Dual
import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
import Foundations.LinearAlgebra.Colength
import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
import MainProof.Data.LevelPrimeCharacters
import AutomorphicTheory.AutomorphicForm.General.UpOperator
import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength
import MainProof.Data.Sizes.Magnitudes
import NumberTheory.ProductFormula.CoordinateMinors
import NumberTheory.ProductFormula.CoordinateColength
import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
import AutomorphicTheory.ThetaLift.Divisibility.SourceMinorCoordinates
import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains

/-! # Source colengths and target minor bounds for Theorem A(b) -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ThetaFunction HeckeColength

@[expose] public section

open Selmer

open ProductFormula

noncomputable section

open scoped NNReal ENNReal Pointwise

/-! ## Standard data -/

namespace AdmissibleData

open Finset

variable {P : Parameters} (D : AdmissibleData P)

/-- The allowed loss is nonnegative away from the level prime and exceptional small primes. -/
private lemma allowedLoss_nonneg_of_ordinaryPrime {p : ℕ} [Fact p.Prime]
    (h_level : p ≠ D.N) (h_mark : ¬(p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p)) :
    0 ≤ D.allowedLoss p := by
  classical
  by_cases h_small : p ∈ D.smallNonsplitPrimes
  · have h_exceptional : ¬D.IsExceptional p := fun he ↦ h_mark ⟨h_small, he⟩
    simp only [allowedLoss, ThetaLift.primeLossByKind, h_small, h_exceptional, dite_true, ite_false]
    exact ordinaryPrimeLoss_nonneg P.d p D.m (fun j ↦ D.n (j + 1)) D.liftColumnCounts
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e)))
      (pow_nonneg (HasLogBound.pos D : 0 < D.x).le _)
      (mul_nonneg (Nat.cast_nonneg _) (ThetaFunction.collisionSum_nonneg P.d p D.a D.aPlaces ∅
        (fun e ↦ D.placeOfInt (-p ^ e)) (Nat.cast_nonneg _)))
  · simp [allowedLoss, ThetaLift.primeLossByKind, h_small, h_level]

section CompositeLiftGauge

open Module Submodule Real Matrix GeneralLinearGroup

/-- The scalar block exponent of the last branching map is the difference of
the two diagram weights. -/
private lemma branchingScalarExponent_last_eq {P : Parameters} (D : AdmissibleData P) (τ : D.Φ) :
    SchurModule.branchingScalarExponent (rankAt (fun _ : D.Φ ↦ D.X D.m))
      (D.liftColumnCounts - fun _ ↦ keptColumnsAt D.k D.t D.halfGap) (D.lastEntry D.m) τ =
      branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ) := by
  simpa only [SchurModule.branchingScalarExponent, diagramWeight_apply, rankAt, card_X, Pi.sub_apply] using
    (branchingWeightSumDiff_eq_sum_columnLoss (D.n D.m) (D.weightX D.m τ) (D.weightY τ)
      (D.liftColumnCounts τ) (keptColumnsAt D.k D.t D.halfGap) (D.lastEntry D.m τ)
      (columnStageRank_pos D.k_pos D.t D.m)
      (fun u ↦ highestWeightEntry_doubledRowParameterAt_eq_add D.k_pos D.k_even D.t_odd
        D.k_add_t_add_one_le_halfGap (D.weight τ) (firstRowExcessAt D.aPlaces D.a τ) D.m u)
      (highestWeightEntry_eq_lastWeightEntryAt_add_sum_columnCountAt
        (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
        D.t_odd D.k_add_t_add_one_le_halfGap (firstRowExcessAt D.aPlaces D.a τ) (D.weight τ) D.m
        (columnStageRank_pos D.k_pos D.t D.m)) (D.keptColumns_le_columnCount τ)).symm

/-- For `p` prime to the twist modulus, bounding the composite lift uses
admissible coefficients and invariance of the glued tensor. -/
private theorem compositeLift_gauge_onLocalSourceModule {P : Parameters} {D : AdmissibleData P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (Ψ : D.Translations →₀ ℂ) {bound : ℝ}
    (h_coeff : Seesaw.IsAdmissibleCoeffs
      (Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) ∩
        Seesaw.translationsSupportedOn D.X {w : FinPlace D.E | ↑(D.M * ϑ.normQ) ∈ w.asIdeal})
      ϑ.normQ 1 (ϑ.Q = ∅) bound Ψ)
    (h_glued : IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1)
      (Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
        (Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
        (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ))
    (hQ : p.Coprime ϑ.normQ) (φ : D.SourceForm) (hφ : φ ∈ D.localSourceModule p)
    (h_ram : φ ∈ D.RamifiedSourceForm) :
    GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  classical
  let translatedDatum := D.translateDatum
  let kernel := D.liftKernel ϑ
  have h_finish {d : Gf D.E (D.X D.m)} {terminal : D.FormX D.m}
      (h_lift : compositeLift ϑ Ψ φ = D.restrictToY terminal)
      (h_diag : ∀ τ : D.Φ,
        Matrix.GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
          diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
            if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 (D.N : ℂ_[p]) NeZero.out else 1)
      (h_bound : GaugeLe (p := p) (κ := D.liftColumnCounts) (e := D.lastEntry D.m)
        d (p ^ (D.allowedLoss p - D.gain p)) terminal) :
      GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
    rw [h_lift]
    let u (τ : D.Φ) : ℂ_[p]ˣ :=
      if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 (D.N : ℂ_[p]) NeZero.out else 1
    refine GaugeLe.of_branchingMap_at_diagonal D.lastIndexEquiv D.isBranchingMap_branching
      (D.piN : D.E) (u := u) h_diag ?_ ?_ h_bound
    · intro τ
      simpa [u, piNPlaces, apply_ite] using norm_weightEmbedding_of_mul_star_eq_prime
        (p := p) D.N_modEq_one_conductor
        D.piN_mul_star τ
    · intro g
      simp only [funext D.branchingScalarExponent_last_eq]
      rfl
  have h_gain (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) : D.gain p = 0 :=
    ThetaFunction.gainAtPrime_eq_zero_of_split_or_cutoff P.d p D.m D.k (a := D.a) D.aPlaces
      (fun e ↦ D.placeOfInt (-p ^ e)) D.weight D.le_of_hasLogBound
      (fun v ↦ (D.weight_mem_Icc v).1) (fun _ ↦ D.le_of_hasLogBound) hp
  have h_free (j : ℕ) (hj : j < D.m) :
      ∀ g : Gf D.E (D.X j), classAut stdRatPoints (D.levelX j) g = ⊥ := by
    apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
    rw [card_X]
    have hjm := D.n_mono hj.le
    omega
  by_cases hN : p = D.N
  · -- At the level prime use the glued tensor and the diagonal base point.
    subst p
    have h_split := D.N_modEq_one_conductor
    let : IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
      P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N h_split
    let diag := D.diagPointN
    have h_mem := D.levelPrime_notMem_smallNonsplitPrimes
    let gluedTensor := ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
      (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
      (P.vacuumScale D.towerExp) (D.ϱ + 1)
    let terminal : D.FormX D.m :=
      LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm
        (pairedTensorLift (D.liftKernel ϑ) (D.ϱ + 1) φ (Ψ.sum fun x a ↦ a • gluedTensor x))
    refine h_finish (d := diag D.m) (terminal := terminal) ?_ ?_ ?_
    · simp only [compositeLift, ThetaLift.restrictPairedTensorLift, terminal, gluedTensor,
        ThetaLift.Seesaw.gluedScaledVacuumTensorSum]
    · exact P.map_adeleExtension_weightEmbedding_levelDiagonalPoint D.towerExp D.N h_split
        (D.InitIndex D.m) D.piNPlaces
    · simp only [allowedLoss, ThetaLift.primeLossByKind, h_mem, ↓reduceDIte, ite_true, terminal]
      rw [h_gain (.inl (Parameters.chiK_eq_one_of_modEq_one h_split)), sub_zero]
      exact gaugeLe_pairedLift_atLevel h_coeff h_glued h_free hφ h_ram
  · -- At the other primes use the expanded chain and base point one.
    obtain ⟨h_expanded_coeff, h_invariant, h_expanded⟩ := expandedChainDatum_spec h_coeff h_glued
    let expanded := ThetaLift.Seesaw.expandGluedChainDatum D.InitIndex D.piNPlaces D.N (D.ϱ + 1) Ψ
    refine h_finish (d := 1)
      (terminal := ThetaLift.weightedChainSum kernel expanded
        translatedDatum D.m φ.val) ?_ ?_ ?_
    · simpa only [ThetaLift.restrictWeightedChainSum, LinearMap.comp_apply, Submodule.subtype_apply,
        translatedDatum, expanded, kernel] using! h_expanded φ
    · intro τ
      simp [Parameters.natCast_notMem_and_star_notMem_placesDividingLevelGenerator_of_ne D.N_modEq_one_conductor D.piN_mul_star hN, p_mem_inducedPlace, Units.ext_iff]
    · have h_local (h : ¬(p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p)) :
          D.localSourceModule p = D.IntegralSourceForm :=
        D.localSourceModule_eq_integral hN h
      have h_integral (x : D.Translations) (_hx : x ∈ expanded.support) : ‖ιₚ (expanded x)‖ ≤ 1 := by
        simpa using h_expanded_coeff.integral x p hQ ιₚ
      have h_chain : IsIntegralWeightedChain (p := p) kernel D.m expanded translatedDatum :=
        ⟨h_free, h_invariant, h_integral⟩
      by_cases h_mem : p ∈ D.smallNonsplitPrimes
      · by_cases h_exc : D.IsExceptional p
        · simpa only [allowedLoss, ThetaLift.primeLossByKind, h_mem, h_exc, dite_true, ite_true] using
            gaugeLe_expandedChain_of_exceptional hQ h_mem h_exc h_expanded_coeff.support_subset h_chain hφ
        · rw [h_local (fun h ↦ h_exc h.2)] at hφ
          simpa only [allowedLoss, ThetaLift.primeLossByKind, h_mem, h_exc, dite_true, ite_false,
            ordinaryPrimeLoss] using
            gaugeLe_expandedChain_of_smallNonsplit hQ
              (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem) h_expanded_coeff.support_subset h_chain hφ
      · rw [h_local (fun h ↦ h_mem h.1)] at hφ
        simp only [allowedLoss, ThetaLift.primeLossByKind, h_mem, hN, dite_false, ite_false]
        have h_split_or_large : chiK P.d p = 1 ∨ D.x₁ ≤ p := by
          simpa only [not_ne_iff] using (Nat.notMem_filter_prime_range_ceil_iff hp.out).1 h_mem
        rw [h_gain h_split_or_large, sub_zero, rpow_zero]
        exact gaugeLe_expandedChain_of_notMem_smallNonsplit hQ hN h_mem h_expanded_coeff.support_subset h_chain hφ

end CompositeLiftGauge

open LevelPlaces.LevelForm in
/-- If `p` is prime to the twist modulus norm `ϑ.normQ`, Theorem A(b) bounds the target
minor norm by `p ^ (#t * ProductFormula.primeSourceColength κ p - n * gainExponent p)`. The coordinates
evaluate the lifted form at class representatives integral above `p`. At each twist the same
representatives work for all embeddings over `p`, including conjugate embeddings. -/
theorem exists_targetMinorCoordinates_projectedPoincare
    {scale : ℂˣ} {g₀ : GInf D.E (D.signsY 0)}
    {t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ}
    (h_scale : IsSeesawScale t₀ g₀ scale) (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ (ι : PrimePadicIso) i, ∃ s ∈ t,
      y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (letI := ι.place
        D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers) : Set _)) :
    ∃ (κ : PrimePadicIso → ℝ≥0∞)
      (coords : ∀ (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (_ : Nat.Primes),
        D.targetTwistedLattice.Space ϑ →ₗ[ℂ] (ValueIndex
          (blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
            (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)) (branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap))) → ℂ),
      (∀ p, ProductFormula.primeSourceColength κ p ≤ D.allowedLoss p * Module.finrank ℂ D.SourceForm) ∧
      ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
        coordinateLattice ι (coords ϑ ι.prime) = D.targetTwistedLattice.lattice ϑ ι ∧
        (coordinateMinorNorm ι ((coords ϑ ι.prime).comp (D.targetTwistedLattice.lift ϑ)) y : ℝ) ≤
          ((ι.prime : ℕ) : ℝ) ^
            (t.card * ProductFormula.primeSourceColength κ ι.prime - n * (D.gainExponent ι.prime : ℝ)) := by
  have h_exists (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :=
    AutomorphicForm.LevelPlaces.exists_primeValueCoords
      (S := D.levelPlaces ϑ.toTameChar)
      (H := blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
        (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m))
      (χ := blockParabolicResidueDetChar (D.levelPlaces ϑ.toTameChar).placeAt
        (blockNumber D.m) Fin.succ
        (fun x l ↦ chainTamePart ϑ.toTameChar l ((D.levelPlaces ϑ.toTameChar).placeAt x)))
      (κ := (branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap))) (e := D.lastEntry D.m)
  choose coords h_coords using h_exists
  have h_source (ι : PrimePadicIso) :
      ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
        coordinateLattice ι cs ≤ D.ramifiedLocalSourceModuleAt ι ∧
        colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤
          ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
    classical
    by_cases hs : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes
    · by_cases he : D.IsExceptional ι.prime
      · simpa only [allowedLoss, ThetaLift.primeLossByKind, hs, he, dite_true, ite_true] using
          D.exists_ramifiedSourceCoordinates_at_exceptionalPrime ι ⟨hs, he⟩
      have hN : (ι.prime : ℕ) ≠ D.N := fun hN ↦
        D.levelPrime_notMem_smallNonsplitPrimes (hN ▸ hs)
      obtain ⟨cs, h_coords, h_colength⟩ :=
        D.exists_ramifiedSourceCoordinates_at_ordinaryPrime ι hN (fun hm ↦ he hm.2)
      refine ⟨cs, h_coords, h_colength.trans ?_⟩
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_rpow (by exact_mod_cast ι.prime.prop.one_le)
      exact mul_nonneg (D.allowedLoss_nonneg_of_ordinaryPrime hN (fun hm ↦ he hm.2))
        (Nat.cast_nonneg _)
    · by_cases hN : (ι.prime : ℕ) = D.N
      · simpa only [allowedLoss, ThetaLift.primeLossByKind, hN,
          D.levelPrime_notMem_smallNonsplitPrimes, dite_false, ite_true] using
          D.exists_ramifiedSourceCoordinates_at_levelPrime ι hN
      simpa only [allowedLoss, ThetaLift.primeLossByKind, hs, hN, dite_false, ite_false,
        zero_mul, Real.rpow_zero, ENNReal.ofReal_one] using
        D.exists_ramifiedSourceCoordinates_at_ordinaryPrime ι hN (fun hm ↦ hs hm.1)
  obtain ⟨κ, h_bound, h_minor⟩ := D.targetTwistedLattice.exists_primeSourceColength_and_coordinateMinor_le
    D.ramifiedIntegralLatticeAt D.ramifiedLocalSourceModuleAt (fun p ↦ D.allowedLoss p * Module.finrank ℂ D.SourceForm)
    (fun p ↦ D.gainExponent p) t (D.projectedPoincareAt g₀ t₀ scale) (y := y) hy h_source coords
    (fun ι ϑ ↦ h_coords ϑ ι)
    (by
      intro ι ϑ hϑ s _ φ hφ
      let : PadicPlace ι.prime := ι.place
      let f := D.poincareAt g₀ t₀ ((scale⁻¹ : ℂˣ).val • (φ : D.SourceForm))
      obtain ⟨Ψ, ⟨h_coeff, h_glued⟩, h_scale_eq⟩ := h_scale ϑ.toTameChar
      have h_seesaw : D.lowerChain ϑ.toTameChar f = compositeLift ϑ.toTameChar Ψ φ.val := by
        simp [f, h_scale_eq]
      have h_gauge := compositeLift_gauge_onLocalSourceModule (D := D) (p := ι.prime) ϑ.toTameChar Ψ
        h_coeff h_glued hϑ φ.val hφ φ.prop
      rw [← h_seesaw] at h_gauge
      rw [D.projectedPoincareAt_apply]
      let : Fintype D.chosenGL := Fintype.ofFinite _
      let rightTranslate := ThetaLift.liftFirstBlockResidue (R := D.RowIndex) (T := Fin D.t)
        (D.levelPlaces ϑ.toTameChar) D.m
      let ρ := D.principalRep (D.spaceY 0)
      let levelLift := D.lowerChainLevelLift ϑ.toTameChar
      have h_translate (u : D.chosenGL) (z : D.PrincipalForm (D.spaceY 0)) (a : Gf D.E (D.Y D.m)) :
          (D.lowerChain ϑ.toTameChar (ρ u z)).val a =
            (D.lowerChain ϑ.toTameChar z).val (a * rightTranslate u) :=
        congrArg (fun F ↦ F.val a) <|
          ThetaLift.algForm_firstBlockLift (R := D.RowIndex) (T := Fin D.t)
            (D.levelPlaces ϑ.toTameChar) D.m ρ (lowerChain ϑ.toTameChar)
            (fun x l ↦ chainTamePart ϑ.toTameChar l ((D.levelPlaces ϑ.toTameChar).placeAt x))
            (hasBlockParabolicLiftLaw_lowerChain ϑ.toTameChar) u z
      have h_e₀_central := D.isCentralProj_e₀
      exact AutomorphicForm.LevelPlaces.zpow_smul_mem_integralForm_of_sum_rightTranslations ι.place
        h_gauge ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
        Finset.univ (fun t : D.chosenGL ↦ Nat.card D.chosenGL * D.e₀.coeff t)
        (fun t ↦ (rightTranslate (t * s)).val)
        (fun t _ ↦ norm_le_one_of_isIntegral _ (h_e₀_central.isChar_card_mul_coeff.isIntegral t))
        (fun t _ ↦ stdLevel_le_localLevel (rightTranslate (t * s)).2)
        (ThetaLift.lift_scaledCentralProjection_translate_apply (ε := D.e₀) (L := levelLift)
        (ρ := ρ) (rightTranslate := rightTranslate) h_translate s f))
  exact ⟨κ, coords, h_bound, fun ι ϑ hϑ ↦ ⟨h_coords ϑ ι, h_minor ι ϑ hϑ⟩⟩

end AdmissibleData

end
