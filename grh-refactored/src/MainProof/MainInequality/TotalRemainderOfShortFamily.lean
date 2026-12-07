module

public import MainProof.Data.ThetaLifts

public import KeyTheorems.ChainVolume.AuxiliaryScalarBounds
public import KeyTheorems.ChainVolume.ChainVolumeLogBounds
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.CriticalPairs
import MainProof.MainInequality.TotalRemainderOfShortFamily.TargetLiftInjectivity
import MainProof.Data.CriticalPairs
public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.PrimeLosses
public import MainProof.Data.PrimeLosses.PrimeLossSums
public import MainProof.MainInequality.TotalRemainderOfShortFamily.PrimeSums
import NumberTheory.ProductFormula.TwistedLattice.ShortFamilyEstimates
public import MainProof.LowerBound.RegularFamilyExistence.PointwiseTwistBounds
public import MainProof.LowerBound.NormalizedChainVolume
public import NumberTheory.ProductFormula.TwistedLattice.ShortFamilyBound
import Foundations.Analysis.General.Analysis.LogEstimates
public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
public import MainProof.Data.StandardGridTriangles
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import MainProof.LowerBound.SpanningAuxiliaryForms
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-!
# Applying the product formula to a family of target forms

Complete the family from the upper bound to a basis using the auxiliary forms
of Theorem C. Apply the product formula to its Gram determinant at the trivial
twist multiplied by the normalized reciprocal of the chain volume.

## Relation to the literature

Source: undetermined. The global estimate follows from the product formula
applied to the normalized Gram determinant.
-/

open AutomorphicForm CyclotomicTower MatrixAlgebra ProductFormula
open AutomorphicForm.LevelPlaces.LevelForm

@[expose] public section

open GoodTwists

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

open ClassField Finset GoodTwists.Selmer Matrix Module NumberField Real UnitaryGroups

variable {P : Parameters} {D : AdmissibleData P}

/-- The primewise loss budget is bounded by the error unit used in the main inequality. -/
lemma primeLossLogBound_le_errorUnit (D : AdmissibleData P) :
    (4 * (2 * D.f * D.a + 5 * D.f * D.a / D.m) +
        (2 * D.f * D.a + 5 * D.f * D.a) + (5 * D.f * D.a + 17 * D.f * D.a)) * log D.x₁ * (1 + log D.x₁) +
        2 * D.m * D.f * D.b * log D.N ≤ D.errorUnit := by
  have hm_one : (1 : ℝ) ≤ D.m := by
    exact_mod_cast (by have := D.ten_thousand_le_m; omega : 1 ≤ D.m)
  have h_div : (5 * D.f * D.a : ℝ) / D.m ≤ 5 * D.f * D.a :=
    div_le_self (by positivity) hm_one
  have h_coeff : (4 * (2 * D.f * D.a + 5 * D.f * D.a / D.m) +
        (2 * D.f * D.a + 5 * D.f * D.a) + (5 * D.f * D.a + 17 * D.f * D.a)) ≤ (57 * D.f * D.a : ℝ) := calc
    _ ≤ (4 * (2 * D.f * D.a + 5 * D.f * D.a) +
        (2 * D.f * D.a + 5 * D.f * D.a) + (5 * D.f * D.a + 17 * D.f * D.a) : ℝ) := by
      gcongr
    _ = _ := by ring
  have h_log : 0 ≤ log D.x₁ := log_nonneg (D.le_of_hasLogBound : 1 ≤ D.x₁)
  calc
    _ ≤ (57 * D.f * D.a : ℝ) * log D.x₁ * (1 + log D.x₁) +
        (2 * D.m * D.f * D.b * log D.N) := by gcongr
    _ ≤ D.errorUnit := by rw [Real.log_exp]; exact D.le_of_hasLogBound

/-- The finite-place loss for the product formula, with the rounded gains subtracted. -/
theorem sum_scaledAllowedLoss_sub_scaledGain_mul_log_le (D : AdmissibleData P) {U S : Finset ℕ}
    (hSU : S ⊆ U) {sourceSize familySize : ℝ} (h_size : 0 ≤ sourceSize)
    (h_support : ∀ p ∈ U, p ∉ S → D.gainExponent p = 0) :
    ∑ p ∈ U, (sourceSize * D.allowedLoss p - familySize * (D.gainExponent p : ℝ)) * log p ≤
      sourceSize * D.errorUnit - familySize * ∑ p ∈ S, (D.gainExponent p : ℝ) * log p :=
  sum_scaledLoss_sub_scaledGain_mul_log_le hSU D.allowedLoss D.gainExponent h_size h_support
    ((D.sum_allowedLoss_mul_log_le U).trans D.primeLossLogBound_le_errorUnit)

/-- The archimedean part of the main amount, before subtracting the weighted prime sums. -/
noncomputable abbrev chainVolumeArchMainAmount (D : AdmissibleData P) : ℝ :=
  D.m * D.k * D.mainPairHeckeJetLog

/-- The finite part of the main amount, from the weighted prime sums. -/
noncomputable abbrev chainVolumeFiniteMainAmount (D : AdmissibleData P) : ℝ :=
  D.m * D.k * ∑ τ : D.Φ, ClassField.weightedPrimeSum P.d D.a D.placeOfInt D.weight (D.weight τ) τ

/-- The stagewise comparison allowance and the finite losses of the lift ratios. -/
noncomputable abbrev chainLiftDeterminantRatioLogError (D : AdmissibleData P) : ℝ :=
  D.chainComparisonArchLogBound + D.m * (D.r * D.projectionDenominatorLogBudget + 10 * D.m * D.x₁ +
    D.k * D.mainPairInverseRatioLogError)

/-- The archimedean log error of the chain reciprocal, from comparison operators and base Hecke values. -/
noncomputable abbrev chainVolumeArchLogError (D : AdmissibleData P) : ℝ :=
  D.targetDim * (D.chainComparisonArchLogBound + D.m * D.k * D.mainPairBaseHeckeLogBound)

/-- The finite log error of the chain reciprocal, from projection and inverse-ratio bounds. -/
noncomputable abbrev chainVolumeFiniteLogError (D : AdmissibleData P) : ℝ :=
  D.targetDim * (D.m * (D.r * D.projectionDenominatorLogBudget +
    (10 * D.m * D.x₁ + D.k * (D.projectionDenominatorLogBudget + 2 * D.x₁))) + D.chainDeterminantRatioScalarLogBound)

/-- The difference of the archimedean and finite main amounts is the main amount. -/
lemma chainVolumeArchMainAmount_sub_finite_eq (D : AdmissibleData P) :
    D.chainVolumeArchMainAmount - D.chainVolumeFiniteMainAmount = D.mainAmount := by
  simp only [chainVolumeArchMainAmount, chainVolumeFiniteMainAmount, mainPairHeckeJetLog,
    ThetaLift.mainPairHeckeJetLog, mainAmount, ClassField.mainAmount, ClassField.directionAmount, sum_sub_distrib]
  ring

/-- The two placewise errors sum to the total volume log error. -/
lemma chainVolumeArchLogError_add_finite_eq (D : AdmissibleData P) :
    D.chainVolumeArchLogError + D.chainVolumeFiniteLogError =
      D.targetDim * (D.chainLiftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound) := by
  simp only [chainVolumeArchLogError, chainVolumeFiniteLogError, mainPairBaseHeckeLogBound,
    ThetaLift.mainPairBaseHeckeLogBound, chainLiftDeterminantRatioLogError,
    mainPairInverseRatioLogError, ThetaLift.mainPairInverseRatioLogError]
  ring

/-- The archimedean bound for the reciprocal is the negative main term plus its log error. -/
lemma chainReciprocalArchLogBound_eq_neg_main_add_error (D : AdmissibleData P) :
    D.chainReciprocalStageArchLogBound = -(D.targetDim : ℝ) * D.chainVolumeArchMainAmount + D.chainVolumeArchLogError := by
  simp only [chainReciprocalStageArchLogBound, chainVolumeArchMainAmount, chainVolumeArchLogError]
  ring

/-- Combine the two reciprocal bounds to express their negative sum in Theorem C. -/
private lemma neg_add_chainVolumeFiniteBound_eq (D : AdmissibleData P) :
    -(D.chainReciprocalStageArchLogBound + (D.targetDim * D.chainVolumeFiniteMainAmount + D.chainVolumeFiniteLogError)) =
      D.targetDim * (D.mainAmount - (D.chainLiftDeterminantRatioLogError +
        D.chainDeterminantRatioScalarLogBound)) := by
  rw [D.chainReciprocalArchLogBound_eq_neg_main_add_error, ← D.chainVolumeArchMainAmount_sub_finite_eq]
  linear_combination -D.chainVolumeArchLogError_add_finite_eq

/-- The inverse-ratio coefficient satisfies `8 ≤ (4 * f + 3) * r`. -/
private lemma eight_le_inverseRatioLogCoefficient (D : AdmissibleData P) :
    (8 : ℝ) ≤ (4 * D.f + 3) * D.r := by
  exact_mod_cast (D.nat_le_of_hasLogBound : 8 ≤ (4 * D.f + 3) * D.r)

/-- The chosen group order satisfies `(4 * f + 3) * r * log chosenGroupOrder + 2 ≤ x₁`. -/
private lemma inverseRatioLogBudget_le (D : AdmissibleData P) :
    ((4 * D.f + 3 : ℝ) * D.r) * log D.chosenGroupOrder + 2 ≤ D.x₁ :=
  D.le_of_hasLogBound

/-- The rank for the residue groups satisfies `1 ≤ r * t`. -/
private lemma one_le_residueRank (D : AdmissibleData P) : 1 ≤ D.r * D.t :=
  D.nat_le_of_hasLogBound

/-- The sum over a finite set of primes of the local logarithmic bounds for the inverse squared
modulus of the auxiliary scalar is at most `2 m² t x₁`. -/
theorem sum_auxiliaryScalarInverseLocalLogBound_le (D : AdmissibleData P)
    (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    ∑ p ∈ U, D.auxiliaryScalarInverseLocalLogBound p ≤
      ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁ :=
  ThetaLift.sum_auxiliaryScalarInverseLocalLogBound_le_of_splitPrimeProductNorm
    D.levelPrime_isSplitPrimeProductNorm
    D.one_le_residueRank D.eight_le_inverseRatioLogCoefficient D.inverseRatioLogBudget_le
    D.m D.t U hU

/-- The tame cup exponent satisfies `2 * tameCupExponent … ≤ 10 ^ 6 * (m / k) * natB / t`. -/
private lemma twice_tameCupExponent_le (D : AdmissibleData P) :
    2 * (PadicHodge.Lift.tameCupExponent D.r ((D.r + D.t) * D.r)
      (D.halfGap ^ 2 + 1) (4 * D.t) : ℝ) ≤ 10 ^ 6 * ((D.m : ℝ) / D.k) * D.natB / D.t := by
  push_cast [PadicHodge.Lift.tameCupExponent]
  exact D.le_of_hasLogBound

/-- The rank used in the projection class bounds is `2 * n m`. -/
private abbrev projectionClassRank (D : AdmissibleData P) : ℕ := 2 * D.n D.m

/-- The rank in the projection class bounds satisfies `1 ≤ projectionClassRank`. -/
private lemma one_le_projectionClassRank (D : AdmissibleData P) : 1 ≤ D.projectionClassRank :=
  (D.nat_le_of_hasLogBound : 1 ≤ D.n D.m).trans (by dsimp [projectionClassRank]; omega)

/-- The logarithmic short-basis count at rank `projectionClassRank` is at most `D.x ^ 29`. -/
private lemma shortBasisLogBound_le (D : AdmissibleData P) :
    ((4 * D.f * D.projectionClassRank ^ 2 : ℕ) : ℝ) *
      log ((1 + 2 * Space.shortBasisConst D.E (Fin D.projectionClassRank)
        (P.q₁ D.towerExp * P.d) ^ 3 : ℕ) : ℝ) ≤ D.x ^ 29 := by
  simp only [Space.shortBasisConst, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [projectionClassRank, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound

/-- The projection class index satisfies `2 * f * projectionClassRank ^ 2 ≤ x ^ 29`. -/
private lemma projectionClassIndex_le (D : AdmissibleData P) :
    ((2 * D.f * D.projectionClassRank ^ 2 : ℕ) : ℝ) ≤ D.x ^ 29 := by
  push_cast
  simpa only [projectionClassRank, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound

/-- The logarithmic rescaling by the level satisfies `x ^ 29 * (1 + log (M * N)) ≤ x ^ 30`. -/
private lemma levelLogScale_le (D : AdmissibleData P) (h_level_pos : (0 : ℝ) < D.M) :
    D.x ^ 29 * (1 + log (D.M * D.N : ℕ)) ≤ D.x ^ 30 := by
  rw [Nat.cast_mul, log_mul h_level_pos.ne' (Nat.cast_ne_zero.2 D.N_prime.ne_zero)]
  exact D.le_of_hasLogBound

/-- The logarithmic class bound is at most `x ^ 30`. -/
private lemma projectionClassLogBound_le (D : AdmissibleData P) :
    log ((2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1)) ≤ D.x ^ 30 :=
  D.le_of_hasLogBound

/-- The explicit `projectionDenominatorLogUpperBound …` is at most `projectionDenominatorLogBudget`. -/
private lemma projectionDenominatorLogUpperBound_le (D : AdmissibleData P) :
    projectionDenominatorLogUpperBound D.f D.r D.t D.halfGap
      D.m D.k D.chosenGroupOrder D.cyclotomicConductor D.natB D.x ≤
        D.projectionDenominatorLogBudget := by
  have h_log : log D.b = D.logB := log_exp _
  simp only [D.cast_natB, projectionDenominatorLogUpperBound,
    projectionGroupOrderLogCoefficientWithLength, h_log]
  exact D.le_of_hasLogBound

/-- The residue level of `M N` lies in the level at the chosen places. -/
private lemma principalLevel_le_chosenLevel_of_level_product (D : AdmissibleData P) :
    principalLevel Unit ((D.M * D.N : ℕ) : RingOfIntegers D.E) ≤ D.chosenLevel := by
  have h_dvd : D.piM * D.piN ∣ ((D.M * D.N : ℕ) : RingOfIntegers D.E) := by
    simp [← D.piM_mul_star, ← D.piN_mul_star, mul_dvd_mul]
  exact (principalLevel_le_of_dvd h_dvd).trans
    (principalLevel_le_levelOf_of_dvd (w := NumberFields.FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      (fun ⟨_, _, hw, _⟩ ↦ hw) (dvd_mul_right ..))

/-- The projection weight bound satisfies `2 ≤ natB`. -/
private lemma two_le_projectionWeightBound (D : AdmissibleData P) : (2 : ℝ) ≤ D.natB := by
  rw [D.cast_natB]
  exact D.le_of_hasLogBound

/-- The projection weight bound satisfies `30 * halfGap ^ 3 ≤ natB`. -/
private lemma cube_halfGap_le_projectionWeightBound (D : AdmissibleData P) :
    (30 : ℝ) * D.halfGap ^ 3 ≤ D.natB := by
  rw [D.cast_natB]
  exact D.le_of_hasLogBound

/-- The projection weight bound also satisfies `120 * halfGap ^ 6 ≤ natB`. -/
private lemma sixth_pow_halfGap_le_projectionWeightBound (D : AdmissibleData P) :
    (120 : ℝ) * D.halfGap ^ 6 ≤ D.natB := by
  rw [D.cast_natB]
  exact D.le_of_hasLogBound

/-- The principal level satisfies `M ≤ natB ^ 22`. -/
private lemma level_le_projectionWeightBound (D : AdmissibleData P) :
    (D.M : ℝ) ≤ (D.natB : ℝ) ^ 22 := by
  simpa only [D.exp_logB] using D.M_mem_Icc.2

/-- The scale of the weights satisfies `⌈x₁⌉₊ ≤ a`. -/
private lemma ceil_logBudget_le_weightScale (D : AdmissibleData P) : ⌈D.x₁⌉₊ ≤ D.a :=
  D.nat_le_of_hasLogBound

/-- For each infinite place `τ`, the weight satisfies `weight τ ≤ a`. -/
private lemma weight_le_weightScale (D : AdmissibleData P) (τ : D.Φ) : (D.weight τ : ℝ) ≤ D.a :=
  D.le_of_hasLogBound

/-- The sum of local reciprocal bounds is at most the finite main term plus its log error. -/
private lemma sum_chainReciprocalLocalLogBound_le
    (D : AdmissibleData P) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    ∑ p ∈ U, D.chainReciprocalLocalLogBound p ≤
      D.targetDim * D.chainVolumeFiniteMainAmount + D.chainVolumeFiniteLogError := by
  exact ThetaLift.sum_chainReciprocalLocalLogBound_le_of_level_and_weights
    (P := P) (stage := D.towerExp)
    (rank := D.r) (length := D.t) (halfGap := D.halfGap) (size := D.natB)
    (steps := D.m) (sourceRank := D.k) (level := D.M) (conductor := D.cyclotomicConductor)
    P.conductor_mem_differentIdeal (D.M * D.N) D.projectionClassRank
    D.one_le_projectionClassRank D.principalLevel_le_chosenLevel_of_level_product
    (by positivity : 0 ≤ D.x)
    (by simpa only [Space.shortBasisConst, Fintype.card_fin] using D.shortBasisLogBound_le)
    D.projectionClassIndex_le
    (D.levelLogScale_le (Nat.cast_pos.2 (NeZero.pos _))) D.projectionClassLogBound_le
    (P.algebraMap_mem_cycloField (s := D.towerExp)) D.t_odd.pos D.twice_tameCupExponent_le
    D.two_le_projectionWeightBound D.cube_halfGap_le_projectionWeightBound
    D.sixth_pow_halfGap_le_projectionWeightBound (NeZero.pos _) D.level_le_projectionWeightBound
    (q := D.levelPrime) (a := D.piM) (residueRank := D.r * D.t)
    D.levelPrime_isSplitPrimeProductNorm
    D.one_le_residueRank D.eight_le_inverseRatioLogCoefficient D.inverseRatioLogBudget_le
    D.projectionDenominatorLogUpperBound_le
    (scale := D.a) (x₁ := D.x₁) P.d D.placeOfInt D.weight (exp_pos _)
    D.ceil_logBudget_le_weightScale (fun τ ↦ (D.weight_mem_Icc τ).1) D.weight_le_weightScale
    D.targetDim U hU

/-- The target dimension times the main amount less the volume errors is bounded by
the covolume and index of an independent family and the cost of completing it. -/
theorem targetDim_mul_mainAmount_sub_le_of_covolumeLe
    (h_target : finrank ℂ D.TargetForm ≠ 0)
    {n : ℕ} {y : Fin n → D.TargetForm} {c δ : ℝ}
    (hy : LinearIndependent ℂ y)
    (hy_covolume : D.targetTwistedLattice.CovolumeLe y c)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {J : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → Nat.Primes → Type} [∀ ϑ p, Fintype (J ϑ p)]
    (coords : ∀ ϑ p, D.targetTwistedLattice.Space ϑ →ₗ[ℂ] J ϑ p → ℂ)
    (h_coords : ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
      coordinateLattice ι (coords ϑ ι.prime) = D.targetTwistedLattice.lattice ϑ ι)
    (he : ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
      (coordinateMinorNorm ι ((coords ϑ ι.prime).comp (D.targetTwistedLattice.lift ϑ)) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ δ) :
    D.targetDim * (D.mainAmount - (D.chainLiftDeterminantRatioLogError +
      D.chainDeterminantRatioScalarLogBound)) ≤
      c + 2 * δ + ((D.targetDim : ℝ) - n) *
        (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b +
          ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁) := by
  -- Choose the twists used in the primewise bound for ‖ι(F (θ ι))‖.
  choose θ h_ratio h_projection using
    AdmissibleData.exists_twist_with_inverseRatio_projection_and_pairing_bounds D
  -- Use F(ϑ) * volume(ϑ) = F(1) * volume(1) and auxiliary forms spanning the target.
  obtain ⟨F, hF, hF_ne, hF_arch, hF_loc⟩ :=
    exists_normalizedChainVolume_of_inverseRatio_projection_and_pairing_bounds h_target
      h_ratio (fun j ι ↦ h_projection ι j)
  obtain ⟨γ, hγ_ne, h_span, hγ_loc⟩ :=
    exists_spanningAuxiliaryForms_of_inverseRatioBounds h_ratio
  have h_bound := D.targetTwistedLattice.neg_le_covolume_add_index_of_span_eq_top
    (A := D.targetDim * D.chainVolumeFiniteMainAmount + D.chainVolumeFiniteLogError) (C := ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁)
    (a := fun p ↦ D.chainReciprocalLocalLogBound p / log p)
    (g := fun p ↦ auxiliaryScalarInverseLocalLogBound D p / log p) (γ := γ)
    D.injective_targetTwistedLattice_lift_one hy S hS hF hF_ne hF_arch θ (fun ι ↦ by
      refine ⟨(hF_loc ι).1, ?_⟩
      rw [Analysis.prime_rpow_div_log_eq_exp _ ι.prime.prop]
      exact (hF_loc ι).2)
    (fun U hU _ ↦ by
      rw [Analysis.sum_div_log_mul_log _ U hU]
      exact D.sum_chainReciprocalLocalLogBound_le U hU)
    hy_covolume coords h_coords he he_sum h_span
    (fun z hz σ ↦
      (normSqAt_eq_re_valueCoord (classAut_lastResidueLevel_eq_bot _) σ (D.Θ 1 z)).symm.trans_le
        (hz.2 σ))
    (fun z hz ι ϑ hϑ ↦ hz.1 ι ϑ hϑ)
    (fun ι ↦ hγ_ne (θ ι)) (fun ι ↦ by
      rw [Analysis.prime_rpow_div_log_eq_exp _ ι.prime.prop]
      exact hγ_loc ι)
    (fun U hU _ ↦ by
      rw [Analysis.sum_div_log_mul_log _ U hU]
      exact D.sum_auxiliaryScalarInverseLocalLogBound_le U hU)
  simpa only [D.neg_add_chainVolumeFiniteBound_eq] using h_bound

/-- Apply the target covolume bound to a short family and subtract its rounded gains. -/
theorem mul_totalRemainder_le_of_short_target_family_stageSum
    (h_target : finrank ℂ D.TargetForm ≠ 0)
    {n : ℕ} {y : Fin n → D.TargetForm} {G Ghat ε δ : ℝ}
    (hy : LinearIndependent ℂ y)
    (hy_short : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), D.targetTwistedLattice.normSqAt (y i) σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder + 2 * G + ε))
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {J : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → Nat.Primes → Type} [∀ ϑ p, Fintype (J ϑ p)]
    (coords : ∀ ϑ p, D.targetTwistedLattice.Space ϑ →ₗ[ℂ] J ϑ p → ℂ)
    (h_coords : ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
      coordinateLattice ι (coords ϑ ι.prime) = D.targetTwistedLattice.lattice ϑ ι)
    (he : ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
      (coordinateMinorNorm ι ((coords ϑ ι.prime).comp (D.targetTwistedLattice.lift ϑ)) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ -(n * Ghat) + δ) :
    n * (D.m * D.totalRemainder) ≤ n * ε + 2 * n * (G - Ghat) + 2 * δ +
      D.targetDim * (D.chainLiftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound) +
      ((D.targetDim : ℝ) - n) * (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b + ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁) := by
  have h_covolume := D.targetTwistedLattice.covolumeLe_of_normSqAt_le hy_short
  have h_bound :=
    targetDim_mul_mainAmount_sub_le_of_covolumeLe h_target hy h_covolume S hS coords h_coords he he_sum
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using hy.fintype_card_le_finrank
  let Lfin := 2 * G - D.chainVolumeFiniteMainAmount
  let Larch := Lfin - D.m * D.totalRemainder
  let Zarch := ThetaLift.auxiliaryFormLogNormSqBound D.x D.b
  let Zfin := ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁
  let Ffin := D.targetDim * D.chainVolumeFiniteMainAmount + D.chainVolumeFiniteLogError
  have h_y_arch :
      n * (D.mainAmount - D.m * D.totalRemainder + 2 * G + ε) ≤
        n * (D.chainVolumeArchMainAmount + Larch) + n * ε := by
    rw [← D.chainVolumeArchMainAmount_sub_finite_eq]
    dsimp only [Larch, Lfin]
    ring_nf
    exact le_rfl
  have h_y_fin : 2 * (-(n * Ghat) + δ) ≤
      -(n : ℝ) * (D.chainVolumeFiniteMainAmount + Lfin) + (2 * n * (G - Ghat) + 2 * δ) := by
    dsimp only [Lfin]
    ring_nf
    exact le_rfl
  have h_product : 0 ≤ (n * (D.mainAmount - D.m * D.totalRemainder + 2 * G + ε) +
        2 * (-(n * Ghat) + δ)) + (D.targetDim - n : ℝ) * (Zarch + Zfin) +
          (D.chainReciprocalStageArchLogBound + Ffin) := by
    dsimp only [Zarch, Zfin, Ffin]
    rw [← D.neg_add_chainVolumeFiniteBound_eq] at h_bound
    linarith only [h_bound]
  have h_cancel := ProductFormula.TwistedLattice.mul_sub_le_of_placewise_logBounds hn_le
    h_y_arch h_y_fin (le_rfl : Zarch ≤ Zarch) (le_rfl : Zfin ≤ Zfin)
    D.chainReciprocalArchLogBound_eq_neg_main_add_error.le
    (le_rfl : Ffin ≤ D.targetDim * D.chainVolumeFiniteMainAmount + D.chainVolumeFiniteLogError) h_product
  have h_remainder : Lfin - Larch = D.m * D.totalRemainder := by
    dsimp only [Larch]
    ring
  rw [h_remainder, D.chainVolumeArchMainAmount_sub_finite_eq, D.chainVolumeArchLogError_add_finite_eq] at h_cancel
  have h_nonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn_le) D.mainAmount_nonneg
  dsimp only [Zarch, Zfin] at h_cancel
  linarith only [h_cancel, h_nonpos]

end AdmissibleData
