module

public import MainProof.Data.PrimeLosses
public import MainProof.Data.TerminalBranching
public import AutomorphicTheory.ThetaLift.Size.CompositeLiftSize
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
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
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Size.ChainSize
public import AutomorphicTheory.ThetaFunction.Galois.JetConjugationData
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Chains.CompositeLogErrors
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
import AutomorphicTheory.ThetaLift.Chains.ResidueMatrixCoefficientBound
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.DirichletL.LegendrePrimeSum
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum
public import MainProof.Data.ChosenLevel
public import MainProof.Data.Defs
public import MainProof.Data.LiftRanks
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.SourceLevel

/-!
# Archimedean bounds for restricted chains and composite lifts

The prime sums bound the archimedean size of the chain after restriction to `Y_m`.
Expanding the glued tensor as a chain datum yields the bound for the composite lift.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

section SizeBound

open Finset Matrix NumberField Real

namespace AdmissibleData

open Parameters Stirling

/-- The logarithmic jet growth bound at step `j`. -/
noncomputable abbrev jetExponent {P : Parameters} (D : AdmissibleData P) (j : ℕ) : ℝ :=
  ThetaLift.jetMapConjugateExponentAt
    (P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j))
    (D.n j) (D.n (j + 1)) D.a (rankAt fun _ : D.Φ ↦ D.X (j + 1))
    D.liftColumnCounts D.jetSize

/-- The sum of the logarithmic jet costs of the rows at step `j`. -/
noncomputable abbrev rowSize {P : Parameters} (D : AdmissibleData P) (j : ℕ) : ℝ :=
  rowSizeSumAt (D.n j) (D.n (j + 1)) D.liftColumnCounts D.jetSize

/-- The four terms of the squared-norm exponent of the composite lift beyond its main term:
row slack, chain expansion, restriction, and the excess of the long-row size. -/
noncomputable def compositeLiftLogError {P : Parameters} (D : AdmissibleData P) : ℝ :=
  ThetaLift.compositeLiftLogError D.levelX D.m
      (ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
          (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ))
      D.jetExponent D.rowSize
    (rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
      (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)))
    (ThetaLift.restrictionLogError D.E D.N D.branchingLogNormSqBound (D.m * D.halfGap))
    (ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum)

/-- The same short-basis and principal-level factors occur in the chain and
in the terminal projection. Their logarithms together fit the class budget. -/
lemma shortBasisClassLog_le {P : Parameters} (D : AdmissibleData P) :
    let f := Core.numInfPlaces D.E
    let r := 2 * D.n D.m
    let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
    (4 * f * r ^ 2 : ℕ) * log c + (2 * f * r ^ 2 : ℕ) * log ↑(D.M * D.N) ≤ D.x ^ 30 := by
  intro f r c
  have h_basis : (4 * f * r ^ 2 : ℕ) * log c ≤ D.x ^ 29 := by
    simpa only [f, r, c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using D.le_of_hasLogBound
  have h_index : (2 * f * r ^ 2 : ℕ) ≤ D.x ^ 29 := by
    simpa only [f, r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using D.le_of_hasLogBound
  calc
    _ ≤ D.x ^ 29 + D.x ^ 29 * log ↑(D.M * D.N) :=
      add_le_add h_basis (mul_le_mul_of_nonneg_right h_index (log_natCast_nonneg _))
    _ = D.x ^ 29 * (1 + log ↑(D.M * D.N)) := by ring
    _ ≤ _ := by simpa using D.le_of_hasLogBound

/-! ## Standard data -/

/-- The standard long-row Stirling excess is at most `32 * (f * a * logB)`. -/
private lemma stirlingLevelExcess_le_standardLogBudget {P : Parameters} (D : AdmissibleData P) :
    ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum ≤
      32 * (D.f * D.a * D.logB) := by
  have h_stirlingSize : D.m * (1 + log D.a / 2) ≤ D.a * D.logB := D.le_of_hasLogBound
  have h_disc_upper : D.M * D.rootDisc / (2 * Real.pi) ≤ exp (23 * D.logB) := by
    simpa only [← exp_nat_mul, Nat.cast_ofNat] using
      (D.le_of_hasLogBound : D.M * D.rootDisc / (2 * Real.pi) ≤ exp D.logB ^ 23)
  have h_disc := le_of_abs_le
    (Real.abs_log_M_mul_rootDisc_le D.le_of_hasLogBound h_disc_upper)
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_card : (#D.aPlaces : ℝ) ≤ Fintype.card D.Φ := by
    exact_mod_cast card_le_univ D.aPlaces
  calc
    _ ≤ (#D.aPlaces : ℝ) * (D.m * (1 + log D.a / 2) +
        D.a * (log (D.M * D.rootDisc / (2 * Real.pi)) + 15 / 2 * D.logB)) := by
      simpa only [ThetaLift.stirlingLevelExcess, jetSize, mainPrimeSum, AdmissibleData.rootDisc] using
        ThetaFunction.card_mul_jetSize_sub_logMean_sub_logLevel_le P D.towerExp D.a D.m D.N D.M
          D.weight D.aPlaces D.logB D.nat_le_of_hasLogBound (NeZero.pos D.M) D.log_N_mem.1
    _ ≤ (#D.aPlaces : ℝ) * (32 * (D.a * D.logB)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith only [h_stirlingSize, mul_le_mul_of_nonneg_left h_disc (Nat.cast_nonneg D.a),
        mul_nonneg (Nat.cast_nonneg D.a) h_log]
    _ ≤ D.f * (32 * (D.a * D.logB)) := mul_le_mul_of_nonneg_right h_card (by positivity)
    _ = _ := by ring

/-- The slack from the standard row-size estimate is at most `errorUnit / 2`. -/
private lemma rowSizeSlackAt_le_half_errorUnit {P : Parameters} (D : AdmissibleData P) :
    rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
      (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)) ≤ D.errorUnit / 2 := by
  have h_length : ((2 * D.a : ℕ) + 1 : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
  have h_box : rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp) ≤ 25 * D.logB := by
    rw [rowSizeBoxCostAt]
    grw [h_length, D.log_M_div_bigOmega_mem_Icc.2, log_pow, log_exp]
    exact le_of_eq (by ring)
  unfold rowSizeSlackAt
  grw [h_box]
  exact D.le_of_hasLogBound

/-- The four errors of the squared-norm exponent together are at most `errorUnit`. -/
lemma compositeLiftLogError_le_errorUnit {P : Parameters} (D : AdmissibleData P) :
    D.compositeLiftLogError ≤ D.errorUnit := by
  let f := Core.numInfPlaces D.E
  let r := 2 * D.n D.m
  let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
  let classLog := (4 * f * r ^ 2 : ℕ) * log c + (2 * f * r ^ 2 : ℕ) * log ↑(D.M * D.N)
  let coeffLog := ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
    (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ)
  let jetCost := ∑ j ∈ range D.m, (D.jetExponent j - D.rowSize j / 2)
  let rowSlack := rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
    (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp))
  let restriction := ThetaLift.restrictionLogError D.E D.N D.branchingLogNormSqBound (D.m * D.halfGap)
  let longRows := ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum
  have h_principal (j : Fin D.m) : principalLevel (D.X j) (D.piM * D.piN) ≤ D.levelX j :=
    principalLevel_le_lastRowCongruenceLevel
      (principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
        (fun ⟨_, _, hw, _⟩ ↦ hw) (by simp)) (dvd_mul_left ..)
  have h_div : D.piM * D.piN ∣ (↑(D.M * D.N) : 𝓞 D.E) := by
    simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
  have h_chain := ThetaLift.chainCombinationLogError_le_of_principalLevels
    D.levelX D.m r (D.piM * D.piN) (G := D.M * D.N) (d := P.q₁ D.towerExp * P.d)
    P.conductor_mem_differentIdeal h_div h_principal
    (fun j ↦ by
      rw [D.card_X]
      exact (D.n_mono j.isLt.le).trans (by dsimp [r]; omega))
    coeffLog D.jetExponent D.rowSize
  have h_raw : D.compositeLiftLogError ≤
      rowSlack + 2 * (D.m * classLog + coeffLog + jetCost) + restriction + longRows :=
    add_le_add (add_le_add (add_le_add (le_refl rowSlack) h_chain) (le_refl restriction)) (le_refl longRows)
  have h_branch : D.branchingLogNormSqBound ≤ D.x ^ 70 := by
    simp only [branchingLogNormSqBound, tallColumnBoxBound, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have h_jet (j : ℕ) (hj : j < D.m) :
      D.jetExponent j - D.rowSize j / 2 ≤ D.x ^ 50 := by
    have h_upper : D.HasLogUpper j (D.logX / 2 + 2) := D.hasLogUpper_of_le hj.le
    have h_rank : rankAt (fun _ : D.Φ ↦ D.X (j + 1)) = fun _ ↦ D.n (j + 1) :=
      funext fun _ ↦ D.card_X (j + 1)
    have h_bound := ThetaLift.jetMapConjugateExponentAt_sub_half_rowSize_le_of_towerBounds
      (a := D.a) (k := D.k) (t := D.t) (m := D.m) (halfGap := D.halfGap)
      (shortBound := D.natB + D.offWeight)
      (P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j)) D.weight
      (firstRowExcessAt D.aPlaces D.a) D.jetSize
      (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
      D.k_add_t_add_one_le_halfGap
      (show D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 from D.nat_le_of_hasLogBound)
      (fun τ ↦ by unfold firstRowExcessAt; split_ifs <;> omega) D.weight_le_natB_add_offWeight
      D.nat_le_of_hasLogBound hj
    unfold jetExponent rowSize
    rw [h_rank]
    refine h_bound.trans ?_
    simp only [vacuumConjugateExponent, columnStageRank, n_apply, Nat.cast_mul, Nat.cast_ofNat]
    exact D.le_of_hasLogBound
  have h_jetCost : jetCost ≤ D.m * D.x ^ 50 := by
    simpa only [jetCost, sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum fun j hj ↦ h_jet j (mem_range.1 hj))
  have h_coeff : coeffLog ≤ D.x ^ 60 := by
    dsimp only [coeffLog]
    rw [ThetaLift.expandedTranslationLogBound, D.card_X,
      seesawChainCoeffBound_residueMatrixCardBound _ _ _ _ _ D.m_eq_two_mul_varrho_add_two]
    exact D.le_of_hasLogBound
  have h_class : classLog ≤ D.x ^ 30 := D.shortBasisClassLog_le
  have h_stirling : longRows ≤ 32 * (D.f * D.a * D.logB) :=
    D.stirlingLevelExcess_le_standardLogBudget
  have h_rest : D.x ^ 70 + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 := by
    have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
    simp only [hx]
    exact D.le_of_hasLogBound
  have h_rows : rowSlack ≤ D.errorUnit / 2 := D.rowSizeSlackAt_le_half_errorUnit
  refine h_raw.trans ?_
  have h_classCost := mul_le_mul_of_nonneg_left h_class (Nat.cast_nonneg D.m)
  dsimp only [restriction, ThetaLift.restrictionLogError]
  linarith only [h_rows, h_classCost, h_coeff, h_jetCost, h_branch, h_stirling, h_rest]

end AdmissibleData

end SizeBound
