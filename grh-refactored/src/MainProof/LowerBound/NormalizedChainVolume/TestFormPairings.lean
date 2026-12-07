module

import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairRankBounds
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.Data.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import KeyTheorems.ChainVolume.CarrierForms.ClassSumExchanges
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
public import MainProof.Data.NearPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import MainProof.Data.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import MainProof.Data.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing -- shake: keep
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.Exchange.NumberTheory.Twists.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import KeyTheorems.ChainVolume.HeckeValues.TestFormPairings
public import MainProof.Data.ChosenResidueGroupOrders
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights

/-!
# Standard test forms for main pairs

The standard level, block ranks and degree bounds specify the test coefficient
and its conjugate bounds.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows Rows

open ThetaLift.Rows

open Exchange

open PoincareMap

noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

/-! ## Standard data -/

namespace AdmissibleData

open CriticalPair

variable {P : Parameters} {D : AdmissibleData P}

/-- The principal `N`-th root of the product of the two untwisted integral algebraic parts for
each tame character, with `N` the number of those characters. -/
noncomputable def integralAlgebraicPartGeometricMean {n : Type} [Fintype n] [DecidableEq n]
    [Fintype (tameChars D.finite_isChosen.toFinset)]
    {q₁ q₃ : tameChars D.finite_isChosen.toFinset → D.CriticalPair}
    (hq₁ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₁ χ).HasEmptyRow n)
    (hq₃ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₃ χ).HasEmptyRow (Fin 4)) : ℂ :=
  ThetaLift.finiteProductGeometricMean
    (fun χ ↦ (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one)
    (fun χ ↦ (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one)

/-- The point of the standard main pair satisfies the lower bound for the last block. -/
lemma twelve_le_mainPair_z {j : D.LiftIndex} {mainPair : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) : 12 ≤ mainPair.z :=
  (ClassField.CriticalPair.IsMainPair.lastBlockRank_bounds hMainPair (by have := D.ten_thousand_le_m; omega)
    (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))).1

/-- The last block of the standard main pair has rank at most the ambient bound. -/
lemma mainPairLastBlockRank_le_t {j : D.LiftIndex} {mainPair : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) : 2 * mainPair.z - 20 ≤ D.t :=
  (ClassField.CriticalPair.IsMainPair.lastBlockRank_bounds hMainPair (by have := D.ten_thousand_le_m; omega)
    (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))).2

/-- The untwisted integral part in the last block for the given tame character. -/
noncomputable def mainPairLastBlockValue {j : D.LiftIndex}
    {mainPair : D.CriticalPair} (hp : mainPair.IsMainPair j)
    (χ : tameChars D.finite_isChosen.toFinset) : ℂ :=
  let pair : D.CriticalPair := emptyRowPairAtLastBlock D.finite_isChosen D.le_of_hasLogBound
    mainPair.z (twelve_le_mainPair_z hp) (mainPairLastBlockRank_le_t hp) χ
  let h_empty : pair.HasEmptyRow (Fin (2 * mainPair.z - 20)) :=
    (emptyRowPairAtLastBlock_spec D.finite_isChosen D.le_of_hasLogBound
    (twelve_le_mainPair_z hp) (mainPairLastBlockRank_le_t hp) χ).2
  pair.integralAlgebraicPart h_empty.hasLiftRank .one

/-- The untwisted integral part in the four-row block for the given tame character. -/
noncomputable def mainPairFourRowBlockValue
    (χ : tameChars D.finite_isChosen.toFinset) : ℂ :=
  let h_rows : Fintype.card (Fin 4) ≤ D.t :=
    (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  let pair : D.CriticalPair := emptyRowPair D.finite_isChosen D.le_of_hasLogBound (Fin 4) (by simp) h_rows χ
  let h_empty : pair.HasEmptyRow (Fin 4) :=
    (emptyRowPair_spec D.finite_isChosen D.le_of_hasLogBound (Fin 4) (by simp) h_rows (by simp) χ).2
  pair.integralAlgebraicPart h_empty.hasLiftRank .one

/-- At the supplied point `y`, the test-form coefficient is the product of the sharpness
vacuum scale, the untwisted empty-row block value, and the character mean of the last two blocks. -/
noncomputable def mainPairTestCoefficient {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y : Fin 12 × Unit → 𝔸f D.E) : ℂ :=
  letI : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  testFormMultiplier P D.towerExp D.M D.lossFactorCount (fun τ ↦ mainPair.negWeight τ - mainPair.z)
    y (q₂.integralAlgebraicPart hq₂.hasLiftRank .one)
    (ThetaLift.finiteProductGeometricMean (mainPairFourRowBlockValue (D := D))
      (mainPairLastBlockValue hMainPair))

/-- The sharpness vacuum contributes at most the exponential of the standard degree budget. -/
private lemma sharpnessVacuumConjugateBound_le_standardExp (D : AdmissibleData P) (degree : D.Φ → ℕ)
    (h_degree : ∀ τ, (degree τ : ℝ) ≤ 2 * D.b) :
    sharpnessVacuumConjugateBound P D.towerExp D.M D.lossFactorCount degree ≤
      exp (D.f * D.m / D.k * D.b) := by
  refine sharpnessVacuumConjugateBound_le_exp P D.towerExp D.M D.lossFactorCount
    (exp_pos D.logB) h_degree ?_
  rw [lossFactorCount]
  exact D.le_of_hasLogBound

/-- The common-level class-count bound is at most `exp (D.x ^ 30)`. -/
private lemma emptyRowClassCountBound_le_exp (D : AdmissibleData P) :
    ThetaLift.emptyRowClassCountFactor P D.towerExp D.M (2 * D.n D.m) ≤ exp (D.x ^ 30) := by
  rw [ThetaLift.emptyRowClassCountFactor_eq_exp]
  let f := Core.numInfPlaces D.E
  let rank := 2 * D.n D.m
  let shortBasis : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * rank) ^ 2) ^ 3
  have h_basis : ((4 * f * rank ^ 2 : ℕ) : ℝ) * log shortBasis ≤ D.x ^ 29 := by
    simpa only [rank, shortBasis, f, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound
  have h_level : ((2 * f * rank ^ 2 : ℕ) : ℝ) ≤ D.x ^ 29 := by
    push_cast
    exact D.le_of_hasLogBound
  calc
    _ ≤ exp (D.x ^ 29 + D.x ^ 29 * log D.M) := exp_le_exp.2
      (add_le_add h_basis (mul_le_mul_of_nonneg_right h_level (log_natCast_nonneg D.M)))
    _ = exp (D.x ^ 29 * (1 + log D.M)) := by congr 1; ring
    _ ≤ _ := exp_le_exp.2 D.le_of_hasLogBound

/-- The logarithmic normalization for an empty-row block of rank at most `D.t`
is bounded by `D.x ^ 33`. -/
private lemma emptyRowMultiplierLog_le (D : AdmissibleData P) (m : ℕ) (hm : m ≤ D.t) :
    log D.chosenGroupOrder + 8 * D.f * (m / 2 : ℕ) * log D.M ≤ D.x ^ 33 := by
  let : D.HasLogUpper (m / 2 : ℕ) (5 * D.logX + 8) :=
    D.hasLogUpper_of_le ((Nat.div_le_self _ _).trans hm)
  exact D.le_of_hasLogBound

/-- The conjugate norm bound for one standard empty-row block of rank `m`. -/
noncomputable abbrev emptyRowConjugateBound (D : AdmissibleData P) (m : ℕ) : ℝ :=
  ThetaLift.emptyRowConjugateNormBound P D.towerExp D.M D.M (2 * D.n D.m)
    (D.r * D.t) m (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)

/-- The class-count, normalization, residue and vacuum factors for one empty-row block
give a conjugate bound of `exp (D.x ^ 34)` at every rank at most `D.t`. -/
private lemma emptyRowConjugateBound_le_exp (D : AdmissibleData P) (m : ℕ) (hm : m ≤ D.t) :
    D.emptyRowConjugateBound m ≤ exp (D.x ^ 34) := by
  let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
  let classSize := ThetaLift.emptyRowClassCountFactor P D.towerExp D.M (2 * D.n D.m)
  let C := (∏ i, ((chosen i).q : ℝ)) ^ m *
    exp (P.vacuumConjugateExponent D.towerExp m + (card D.Φ * m : ℕ) * log 4)
  have h_conjugateBound : D.emptyRowConjugateBound m =
      exp (log D.chosenGroupOrder + 8 * D.f * (m / 2 : ℕ) * log D.M) *
        (classSize * (classSize * C) ^ 2) := rfl
  rw [h_conjugateBound]
  let : D.HasLogUpper m (5 * D.logX + 8) := D.hasLogUpper_of_le hm
  have h_class : classSize ≤ exp (D.x ^ 30) := emptyRowClassCountBound_le_exp D
  have h_multiplier : log D.chosenGroupOrder + 8 * D.f * (m / 2 : ℕ) * log D.M ≤ D.x ^ 33 :=
    emptyRowMultiplierLog_le D m hm
  have h_residue : (∏ i, ((chosen i).q : ℝ)) = (D.M ^ D.f : ℝ) := by
    exact_mod_cast (D.prod_q_chosenPlace : (∏ i, (chosen i).q) = D.M ^ D.f)
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  calc
    _ ≤ exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2) := by
      have h_nonneg : 0 ≤ classSize := by
        simp only [classSize, ThetaLift.emptyRowClassCountFactor_eq_exp]
        exact (exp_pos _).le
      gcongr
    _ ≤ _ := by
      apply le_exp_of_log_le
      simpa [C, h_residue, Parameters.vacuumConjugateExponent, log_mul, NeZero.ne] using D.le_of_hasLogBound

/-- The size of the frame required by the test coefficient. -/
noncomputable abbrev mainPairTestLevelFrame (D : AdmissibleData P) : ℕ :=
  D.q₁ * P.pairedOrbitLength D.towerExp +
    ⌈6 * D.f * D.b⌉₊ * (D.q₁ + P.pairedOrbitLength D.towerExp)

/-- The paired period and degree budget give a frame of size `q₁ * period + R * (q₁ + period) ≤ M`. -/
lemma mainPairTestLevelFrame_le (D : AdmissibleData P) :
    D.mainPairTestLevelFrame ≤ D.M := by
  let period := P.pairedOrbitLength D.towerExp
  have h_pow : D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) := by
    rw [hasLogUpper_iff, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact P.pow_ceilLogQ₁_le_exp D.towerExp D.le_of_hasLogBound
  have h_short : (period : ℝ) ≤ D.b :=
    pairedOrbitLength_le_of_dualBasis_bound P D.towerExp
      (fun τ ↦ one_le_norm_phi_relDifferentGen τ D.le_of_hasLogBound) (by
        dsimp only
        exact D.le_of_hasLogBound)
  have h_log : D.HasLogUpper period D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
  exact D.nat_le_of_hasLogBound

/-- The standard point bound satisfies `t ≤ 4 * b`. -/
lemma t_le_four_mul_b (D : AdmissibleData P) : (D.t : ℝ) ≤ 4 * D.b :=
  D.le_of_hasLogBound

/-- The standard block rank `2 * n_m` is at least `t`. -/
lemma t_le_two_mul_finalRank (D : AdmissibleData P) : D.t ≤ 2 * D.n D.m :=
  (D.nat_le_of_hasLogBound : D.t ≤ D.n D.m).trans (Nat.le_mul_of_pos_left _ two_pos)

/-- The square of twice the standard block rank is smaller than the first residue cardinality. -/
lemma sq_four_mul_finalRank_lt_levelPrime_zero (D : AdmissibleData P) :
    (2 * (2 * D.n D.m)) ^ 2 < D.levelPrime 0 := by
  let rank := 2 * D.n D.m
  have h_rank : rank ≤ 4 * D.n D.m := by dsimp [rank]; omega
  have h_size : (2 * rank) ^ 2 < D.levelPrime 0 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank) 2).trans_lt D.nat_lt_of_hasLogBound
  exact h_size

/-- The standard block rank `2 * n_m` is at most the ambient rank `r * t`. -/
lemma two_mul_finalRank_le_rowCount_mul_t (D : AdmissibleData P) : 2 * D.n D.m ≤ D.r * D.t :=
  D.nat_le_of_hasLogBound

/-- The standard split level and its generator satisfy `IsSharpnessLevel`. -/
lemma isSharpnessLevel_piMBar (D : AdmissibleData P) : IsSharpnessLevel P D.towerExp D.M D.piMBar :=
  IsSharpnessLevel.of_split_levelPrimes D.levelPrime D.levelPrime_prime
    D.levelPrime_modEq_one D.piMBar_mul_star

section MainPairCoefficientFacts

variable {j : D.LiftIndex} {mainPair : D.CriticalPair}

/-- The main-pair degrees satisfy `SharpnessDegreeConditions` for the standard weight and cutoff. -/
private lemma mainPairTestDegreeConditions (hMainPair : mainPair.IsMainPair j) :
    SharpnessDegreeConditions D.weight D.k D.lossFactorCount D.b D.logB (D.a / D.x₁)
      (Finsupp.equivFunOnFinite.symm (fun x : D.Φ × Unit ↦ mainPair.negWeight x.1 - mainPair.z)) := by
  let degree := fun τ : D.Φ ↦ mainPair.negWeight τ - mainPair.z
  have h_degree (τ : D.Φ) : (degree τ : ℝ) ∈ Set.Icc (D.weight τ : ℝ) (D.weight τ + D.x ^ 42) := by
    have h_lower : D.weight τ + D.t ≤ D.liftWeight j τ := by
      rw [D.liftWeight_eq j τ]
      have := D.k_add_t_add_one_le_halfGap
      omega
    exact ClassField.CriticalPair.IsMainPair.rowLength_mem_Icc hMainPair τ h_lower
      (D.liftWeight_le_weight_add (by linarith [hMainPair.j_mem.2]) τ)
  let ν : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ degree x.1
  have h_near : IsDegreeInWeightInterval D.weight (D.x ^ 42) ν :=
    ⟨fun τ ↦ (Set.mem_Icc.1 (h_degree τ)).1, fun τ ↦ (Set.mem_Icc.1 (h_degree τ)).2⟩
  exact h_near.toSharpnessDegreeConditions_of_partnerBounds D.weight_add_x_pow_le_two_mul_b
    (D.le_of_hasLogBound : D.x ^ 42 ≤ (⌈6 * D.b / D.k⌉₊ : ℝ))
    D.towerExp_ne_zero D.k_pos (Real.exp_pos D.logB).le
    D.le_of_hasLogBound D.le_of_hasLogBound D.le_of_hasLogBound

/-- Three times the total main-pair degree is at most `⌈6 * f * b⌉₊`. -/
lemma mainPairTestTripleDegree_le (hMainPair : mainPair.IsMainPair j) :
    3 * (Finsupp.equivFunOnFinite.symm
      (fun x : D.Φ × Unit ↦ mainPair.negWeight x.1 - mainPair.z)).degree ≤ ⌈6 * D.f * D.b⌉₊ := by
  let ν : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ mainPair.negWeight x.1 - mainPair.z
  have h_conditions := mainPairTestDegreeConditions hMainPair
  refine Finsupp.mul_degree_le_of_forall_le (b := 2 * D.b) ν 3 (fun x ↦ h_conditions.2.1 x.1) ?_
  convert Nat.le_ceil (6 * D.f * D.b) using 1
  simp only [Fintype.card_prod, Fintype.card_unit, Nat.mul_one]
  ring

/-- The standard main-pair degrees admit `HasSharpnessCouplings` for the sparse weight. -/
lemma mainPairTestHasSharpnessCouplings (hMainPair : mainPair.IsMainPair j) :
    HasSharpnessCouplings P D.towerExp D.k D.lossFactorCount D.weight
      (Finsupp.equivFunOnFinite.symm (fun x : D.Φ × Unit ↦ mainPair.negWeight x.1 - mainPair.z)) := by
  have h_cut : 2 * D.b / D.k ≤ D.lossFactorCount := by
    calc
      _ ≤ 6 * D.b / D.k := by
        gcongr
        norm_num
      _ ≤ _ := Nat.le_ceil _
  have h_weights : P.IsWeightOnSparseClass D.towerExp _ D.bPlaces D.weight D.b (D.a / D.x₁) :=
    { sparse := D.sparse
      sameClass := fun {u v} hu hv ↦
        (D.placeClass_of_mem_bPlaces u hu).trans (D.placeClass_of_mem_bPlaces v hv).symm
      eq_on := fun τ hτ ↦ by rw [D.weight_eq_ite, ite_eq_left hτ, D.cast_natB]
      eq_off := fun τ hτ ↦ by rw [D.cast_weight, ite_eq_right hτ]
      le_onWeight := D.weight_le_b }
  exact CyclotomicTower.Parameters.hasSharpnessCouplings_of_nearPairs
    h_weights (HasLogBound.pos D).le (by positivity) (by exact_mod_cast D.k_pos)
    (D.le_of_hasLogBound : (D.k : ℝ) ≤ 2 ^ D.towerExp)
    (D.nat_le_of_hasLogBound : P.d ≤ D.k) (Nat.le_mul_of_pos_right _ D.t_odd.pos)
    h_cut (mainPairTestDegreeConditions hMainPair)

/-- The tame character of a main pair is nontrivial at each chosen place. -/
lemma mainPair_tamePart_ne_one_at_chosenPlace (hMainPair : mainPair.IsMainPair j)
    (i : (k : Fin 2) × D.ChosenPlace k) :
    mainPair.tamePart (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime i) ≠ 1 := by
  obtain ⟨hj_pos, hj_le⟩ := hMainPair.j_mem
  have h_ramified := ClassField.CriticalPair.IsMainPair.isRamified hMainPair
    (NumberFields.residueChar_zpow_ne_one_iff D.chiMLocal D.IsChosen
      (fun hw ↦ FinPlace.orderOf_residueCharOnDivisors hw)
      (fun _ ↦ D.chiMLocal_eq_one_of_not_isChosen)
      (Parameters.q₁_mul_d_dvd_q₂ (P := P) (s := D.towerExp))
      (D.nat_lt_of_hasLogBound : 8 * D.m < P.q₁ D.towerExp * P.d)
      j (by omega) (by omega))
  exact (h_ramified _).2 i.2.2.1

/-- The main-pair length satisfies `45 < 2 * z`. -/
lemma fortyFive_lt_two_mul_mainPair_z (hMainPair : mainPair.IsMainPair j) : 45 < 2 * mainPair.z := by
  have := hMainPair.z_mem.1
  have := D.ten_thousand_le_m
  omega

/-- The product of the vacuum and three empty-row bounds is at most
`exp (f * m / k * b + 3 * x ^ 34)` for the standard main pair. -/
lemma mainPairTestConjugateBounds_le_exp (hMainPair : mainPair.IsMainPair j) :
    sharpnessVacuumConjugateBound P D.towerExp D.M D.lossFactorCount
        (fun τ : D.Φ ↦ mainPair.negWeight τ - mainPair.z) *
      D.emptyRowConjugateBound 4 *
      (D.emptyRowConjugateBound 4 * D.emptyRowConjugateBound (2 * mainPair.z - 20)) ≤
      exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) := by
  let degree := fun τ : D.Φ ↦ mainPair.negWeight τ - mainPair.z
  have h_conditions := mainPairTestDegreeConditions hMainPair
  have h_vacuum := sharpnessVacuumConjugateBound_le_standardExp D degree (fun τ ↦ h_conditions.2.1 τ)
  have h₄ := emptyRowConjugateBound_le_exp D 4 D.nat_le_of_hasLogBound
  have h_last := emptyRowConjugateBound_le_exp D (2 * mainPair.z - 20) (mainPairLastBlockRank_le_t hMainPair)
  have h_nonneg (m : ℕ) : 0 ≤ D.emptyRowConjugateBound m := by
    rw [emptyRowConjugateBound.eq_def, ThetaLift.emptyRowConjugateNormBound.eq_def]
    rw [ThetaLift.emptyRowClassCountFactor_eq_exp]
    exact mul_nonneg (exp_nonneg _) (mul_nonneg (exp_nonneg _) (sq_nonneg _))
  calc
    _ ≤ exp (D.f * D.m / D.k * D.b) * exp (D.x ^ 34) * (exp (D.x ^ 34) * exp (D.x ^ 34)) :=
      mul_le_mul (mul_le_mul h_vacuum h₄ (h_nonneg 4) (exp_nonneg _))
        (mul_le_mul h₄ h_last (h_nonneg _) (exp_nonneg _))
        (mul_nonneg (h_nonneg 4) (h_nonneg _)) (mul_nonneg (exp_nonneg _) (exp_nonneg _))
    _ = _ := by
      simp only [← exp_add]
      ring_nf

end MainPairCoefficientFacts

end AdmissibleData

end
