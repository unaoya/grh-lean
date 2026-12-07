module

public import MainProof.Data.DescentPairOfData

public import KeyTheorems.ChainVolume.AuxiliaryScalarBounds
public import KeyTheorems.ChainVolume.ChainVolumeLogBounds
public import MainProof.Data.TargetWeylDimension
public import MainProof.Data.TargetFormDimension
public import MainProof.Data.TargetTwistedLattice
import MainProof.Data.TargetLiftInjectivity
public import MainProof.Data.LiftVolumeLogBounds
public import MainProof.Data.MainPairHeckeBounds
import MainProof.Data.MainPairInverseRatioLogError
public import MainProof.Data.RegularTwistLogBounds
public import MainProof.Data.PrimeLosses
public import MainProof.MainInequality.TotalRemainderOfShortFamily.PrimeSums
import NumberTheory.ProductFormula.TwistedLattice.ShortFamilyEstimates
public import MainProof.LowerBound.RegularFamilyExistence.PointwiseTwistBounds
public import MainProof.LowerBound.NormalizedChainVolume
public import NumberTheory.ProductFormula.TwistedLattice.ShortFamilyBound
import Foundations.Analysis.General.Analysis.LogEstimates
public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
public import MainProof.Data.StandardGridTriangles
public import MainProof.Data.ChosenLevel
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.ChosenResidueGroupOrders
public import MainProof.Data.Defs
public import MainProof.Data.GoodTypes
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.GridNodes
public import MainProof.Data.PrincipalForms
public import MainProof.Data.RegularTwistBounds
public import MainProof.Data.RowChainLift
public import MainProof.Data.RowIndices
public import MainProof.Data.RowLiftData
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.RegularFamilyBudget
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.TargetParameter
public import MainProof.Data.TerminalResidueLevel
public import MainProof.Data.WeightParameters
public import MainProof.LowerBound.SpanningAuxiliaryForms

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

/-- The finite-place loss for the product formula, with the rounded gains subtracted. -/
theorem sum_scaledAllowedLoss_sub_scaledGain_mul_log_le (D : AdmissibleData P) {U S : Finset ℕ}
    (hSU : S ⊆ U) {sourceSize familySize : ℝ} (h_size : 0 ≤ sourceSize)
    (h_support : ∀ p ∈ U, p ∉ S → D.gainExponent p = 0) :
    ∑ p ∈ U, (sourceSize * D.allowedLoss p - familySize * (D.gainExponent p : ℝ)) * log p ≤
      sourceSize * D.errorUnit - familySize * ∑ p ∈ S, (D.gainExponent p : ℝ) * log p :=
  sum_scaledLoss_sub_scaledGain_mul_log_le hSU D.allowedLoss D.gainExponent h_size h_support
    (D.sum_allowedLoss_mul_log_le_errorUnit U)

/-- The archimedean log error is `chainReciprocalArchLogBound + targetDim * mainAmount`. -/
private noncomputable abbrev chainVolumeArchLogError (D : AdmissibleData P) : ℝ :=
  D.chainReciprocalArchLogBound + D.targetDim * D.mainAmount

/-- The volume log error is `targetDim * (m * liftDeterminantRatioLogError + chainDeterminantRatioScalarLogBound)`. -/
private noncomputable abbrev chainVolumeLogError (D : AdmissibleData P) : ℝ :=
  D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound)

/-- The finite-place log error is `chainVolumeLogError - chainVolumeArchLogError`. -/
private noncomputable abbrev chainVolumeFiniteLogError (D : AdmissibleData P) : ℝ :=
  D.chainVolumeLogError - D.chainVolumeArchLogError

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

/-- The archimedean and finite-place terms of the normalized reciprocal together
are bounded by the chain volume error minus the target dimension times the main term. -/
private lemma chainReciprocalArchLogBound_add_sum_local_le (D : AdmissibleData P) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    D.chainReciprocalArchLogBound + ∑ p ∈ U, D.chainReciprocalLocalLogBound p ≤
      D.chainVolumeLogError - D.targetDim * D.mainAmount := by
  rw [D.chainReciprocalArchLogBound_eq_mainPairHecke]
  refine (ThetaLift.chainReciprocalLogBound_add_sum_le_of_level_and_weights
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
    D.targetDim D.comparisonOperatorArchLogBound D.mainPairBaseHeckeLogBound
    D.mainPairHeckeJetLog U hU).trans_eq ?_
  simp only [chainVolumeLogError, mainPairBaseHeckeLogBound, mainPairHeckeJetLog,
    chainDeterminantRatioScalarLogBound,
    liftDeterminantRatioLogError, mainPairInverseRatioLogError, mainAmount, ClassField.directionAmount,
    sum_sub_distrib]
  ring

/-- Apply the short-family lattice bound with the normalized chain reciprocal
and the auxiliary forms of Theorem C. The loss from the volume is the sum of the
archimedean and primewise bounds. -/
theorem mul_totalRemainder_le_of_short_target_family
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
      D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound) +
      ((D.targetDim : ℝ) - n) * (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b + ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁) := by
  -- Choose the twists used in the primewise bound for ‖ι(F (θ ι))‖.
  choose θ h_ratio h_projection using
    AdmissibleData.exists_twist_with_inverseRatio_projection_and_pairing_bounds D
  -- Use F(ϑ) * volume(ϑ) = F(1) * volume(1) and auxiliary forms spanning the target.
  obtain ⟨F, hF, hF_ne, hF_arch, hF_loc⟩ :=
    exists_normalizedChainVolume_of_inverseRatio_projection_and_pairing_bounds h_target
      h_ratio (fun j ι ↦ h_projection ι j)
  obtain ⟨γ, hγ_ne, h_span, hγ_loc⟩ :=
    exists_spanningAuxiliaryForms_of_inverseRatioBounds h_ratio
  -- Bound ‖σ(F 1)‖ by exp(−dim * mainAmount + chainVolumeArchLogError).
  have h_arch_exponent :
      -(D.targetDim * D.mainAmount) + D.chainVolumeArchLogError = D.chainReciprocalArchLogBound := by
    dsimp only [chainVolumeArchLogError]
    ring
  have h_arch (σ : ℂ ≃+* ℂ) :
      ‖σ (F 1)‖ ≤ exp (-(D.targetDim * D.mainAmount) + D.chainVolumeArchLogError) := by
    rw [h_arch_exponent]
    exact hF_arch σ
  -- Bound n * (m * totalRemainder) by the short-family, volume, and completion losses.
  have h_bound := D.targetTwistedLattice.mul_remainder_le_of_short_family (M := D.mainAmount)
    (A := D.chainVolumeFiniteLogError) (C := ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁)
    (a := fun p ↦ D.chainReciprocalLocalLogBound p / log p)
    (c := fun p ↦ auxiliaryScalarInverseLocalLogBound D p / log p) (γ := γ)
    D.injective_targetTwistedLattice_lift_one hy S hS hF hF_ne h_arch θ (fun ι ↦ by
      refine ⟨(hF_loc ι).1, ?_⟩
      rw [Analysis.prime_rpow_div_log_eq_exp _ ι.prime.prop]
      exact (hF_loc ι).2)
    (fun U hU _ ↦ by
      rw [Analysis.sum_div_log_mul_log _ U hU]
      dsimp only [chainVolumeFiniteLogError, chainVolumeLogError, chainVolumeArchLogError]
      linarith only [D.chainReciprocalArchLogBound_add_sum_local_le U hU])
    hy_short coords h_coords he he_sum h_span
    (fun z hz σ ↦
      (normSqAt_eq_re_valueCoord (classAut_lastResidueLevel_eq_bot _) σ (D.Θ 1 z)).symm.trans_le
        (hz.2 σ))
    (fun z hz ι ϑ hϑ ↦ hz.1 ι ϑ hϑ)
    (fun ι ↦ hγ_ne (θ ι)) (fun ι ↦ by
      rw [Analysis.prime_rpow_div_log_eq_exp _ ι.prime.prop]
      exact hγ_loc ι)
    (fun U hU _ ↦ by
      rw [Analysis.sum_div_log_mul_log _ U hU]
      exact ThetaLift.sum_auxiliaryScalarInverseLocalLogBound_le_of_splitPrimeProductNorm
        D.levelPrime_isSplitPrimeProductNorm
        D.one_le_residueRank D.eight_le_inverseRatioLogCoefficient D.inverseRatioLogBudget_le
        D.m D.t U hU) D.mainAmount_nonneg
  -- The volume contributions add to chainVolumeLogError = dim * (m * liftError + scalarError).
  calc
    n * (D.m * D.totalRemainder) ≤
        n * ε + 2 * n * (G - Ghat) + 2 * δ + D.chainVolumeArchLogError + D.chainVolumeFiniteLogError +
          ((D.targetDim : ℝ) - n) * (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b +
            ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁) := h_bound
    _ = _ := by
      simp only [chainVolumeFiniteLogError, chainVolumeLogError]
      ring

end AdmissibleData
