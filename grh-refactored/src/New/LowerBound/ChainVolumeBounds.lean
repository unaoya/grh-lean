module

public import New.ThetaLift.LowerRow.TargetLattice
public import New.LowerBound.SingleLiftVolumeReciprocal
public import New.LowerBound.ChainVolumeReciprocal
public import New.LowerBound.ChainDeterminants.ChainGramForms
public import New.LowerBound.RegularFamily
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation

/-!
# Normalization and bounds for the volume of a lift chain

The chain reciprocal is defined from the comparison operators, the vacuum point,
and the modulus exponent. Its product with the chain volume is invariant under
twisting. The archimedean and primewise estimates give explicit logarithmic bounds.

## Relation to the literature

Source: undetermined. The bounds combine the comparison operator with the
normalized Rallis determinants.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil

@[expose] public section

namespace New.Data

open Finset LinearMap Module Real LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

/-- The archimedean estimate for the chain reciprocal, before the jet terms are
combined with the finite prime sums. -/
noncomputable def chainReciprocalArchLogBound (D : Data P) : ℝ :=
  D.m * (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2) +
    D.k * (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
      2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))))

/-- The primewise bound for a single normalized lift volume reciprocal. -/
noncomputable def liftReciprocalLocalLogBound (D : Data P) (p : ℕ) : ℝ :=
  D.targetDim * (D.r * D.regularProjectionLogBound p +
    D.k * (D.mainPairProjectionPairingLogBound p + 2 * D.regularRatioLogBound p +
      2 * (D.localPrimeSumTotal p * log p)) + 10 * D.m * D.regularRatioLogBound p)

/-- The primewise bound for the chain reciprocal, including its ratio factor. -/
noncomputable def chainReciprocalLocalLogBound (D : Data P) (p : ℕ) : ℝ :=
  D.targetDim * (D.m.choose 2 * (D.t * D.regularRatioLogBound p)) +
    D.m * liftReciprocalLocalLogBound D p

/-- Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. -/
lemma chainReciprocalLogBound_add_sum_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    chainReciprocalArchLogBound D + ∑ p ∈ T, chainReciprocalLocalLogBound D p ≤
      D.targetDim * (D.m * D.liftDeterminantRatioLogError +
        D.chainDeterminantRatioScalarLogBound - D.mainAmount) := by
  have h_ratio := (D.sum_regularRatioLogBound_le T hT).trans D.regularRatioLogSumBound_le_x₁
  have h_projection := (D.sum_regularProjectionLogBound_le T hT).trans
    D.regularProjectionLogSumBound_le_projectionDenominatorLogBudget
  have h_pairing := (D.sum_mainPairProjectionPairingLogBound_le T hT).trans
    D.regularDenominatorLogSumBound_le_projectionDenominatorLogBudget
  have h_primes := D.sum_localPrimeSumTotal_mul_log_le T hT
  simp only [nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum] at h_primes
  calc
    _ ≤ chainReciprocalArchLogBound D +
        (D.targetDim * (D.m.choose 2 * (D.t * D.x₁)) +
          D.m * (D.targetDim * (D.r * D.projectionDenominatorLogBudget +
            D.k * (D.projectionDenominatorLogBudget + 2 * D.x₁ +
              ∑ τ : D.Φ, D.primeSum (D.weight τ) τ) + 10 * D.m * D.x₁))) := by
      simp only [chainReciprocalLocalLogBound, liftReciprocalLocalLogBound, sum_add_distrib, ← mul_sum]
      gcongr
    _ = _ := by
      simp only [chainReciprocalArchLogBound, chainDeterminantRatioScalarLogBound,
        liftDeterminantRatioLogError, mainPairInverseRatioLogError, mainAmount, directionAmount,
        sum_sub_distrib]
      ring

section VacuumPoint

variable {q₂ : D.CriticalPair} (hq₂ : q₂.HasEmptyRow (Fin 4))
  (y₀ : Fin 12 × Unit → 𝔸f D.E)

/-- The normalized main-pair reciprocal using the test coefficient at the
supplied vacuum point. -/
noncomputable def mainPairReciprocalAtVacuumPoint (j : D.LiftIndex) (a : ↥(heckeMainIndices D)) :
    D.Twist → ℂ :=
  let hp := isMainPair_lowerPoint_exchangePair_none j a.2
  normalizedMainPairReciprocal hp (mainPairEmptyRow_hasEmptyRow hp) (mainPairTestCoefficient hp hq₂ y₀)

private lemma mainPairReciprocalAtVacuumPoint_mul_ratio (j : D.LiftIndex)
    (a : ↥(heckeMainIndices D)) (ϑ : D.Twist) :
    mainPairReciprocalAtVacuumPoint hq₂ y₀ j a ϑ * ((exchangePair j none).lowerPoint a).ratio ϑ =
      mainPairReciprocalAtVacuumPoint hq₂ y₀ j a 1 :=
  let hp := isMainPair_lowerPoint_exchangePair_none j a.2
  normalizedMainPairReciprocal_mul_ratio hp (mainPairEmptyRow_hasEmptyRow hp)
    (mainPairTestCoefficient hp hq₂ y₀) ϑ

variable (chainExponent : ℤ)
  (U : ∀ (j : D.LiftIndex) (ϑ : D.Twist), End ℂ (D.descentPair ϑ j).FormV)

/-- The chain reciprocal with the comparison operators and vacuum point fixed
across all twists. -/
noncomputable def chainVolumeReciprocalAtVacuumPoint (ϑ : D.MFoldTwist) : ℂ :=
  let jOf (a : ↥(Icc 1 D.m)) : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  ThetaLift.normalizedChainVolumeReciprocal (m := D.m) D.TargetForm ϑ.toAutChar
    {w : FinPlace D.E | D.IsChosen w} ϑ.Q D.untwistedLiftChar D.t chainExponent
    (fun a ↦ D.goodLift (ϑ.powTwist (jOf a)) (jOf a))
    (fun a ↦ U (jOf a) (ϑ.powTwist (jOf a)))
    (fun a ↦ liftHeckeFactors (jOf a) (ϑ.powTwist (jOf a))
      (mainPairReciprocalAtVacuumPoint hq₂ y₀ (jOf a)))

private lemma chainVolumeReciprocalAtVacuumPoint_eq (ϑ : D.MFoldTwist) :
    chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U ϑ =
      (chainNormQRatioFactor D chainExponent ϑ : ℂ)⁻¹ ^ D.targetDim *
        ∏ a ∈ (Icc 1 D.m).attach,
          let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
          let t := ϑ.powTwist j
          normalizedLiftVolumeReciprocal j t (U j t) (mainPairReciprocalAtVacuumPoint hq₂ y₀ j) := rfl

private lemma chainVolumeReciprocalAtVacuumPoint_one :
    chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U 1 =
      ∏ a ∈ (Icc 1 D.m).attach,
        let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
        normalizedLiftVolumeReciprocal j 1 (U j 1) (mainPairReciprocalAtVacuumPoint hq₂ y₀ j) := by
  have h_pow (j : D.LiftIndex) : (1 : D.MFoldTwist).powTwist j = 1 := by
    have h_inj : Function.Injective (Twist.toTameChar (D := D)) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      simpa only [Twist.mk.injEq] using h
    have h_tame : (1 : D.MFoldTwist).pow j = (TameChar.one : D.TameChar) := by
      rw [TameChar.pow]
      congr 1 <;> exact one_pow (j : ℕ)
    exact h_inj h_tame
  rw [chainVolumeReciprocalAtVacuumPoint_eq, chainNormQRatioFactor_one, Complex.ofReal_one,
    inv_one, one_pow, one_mul]
  refine prod_congr rfl fun a _ ↦ ?_
  let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  exact congrArg (fun t ↦ normalizedLiftVolumeReciprocal j t (U j t)
    (mainPairReciprocalAtVacuumPoint hq₂ y₀ j)) (h_pow j)

variable {U}

/-- The product of the chain volume and its normalized reciprocal is independent
of the twist. -/
lemma chainVolumeReciprocalAtVacuumPoint_mul_volume {C : ℝ}
    (h_one : ∀ j : D.LiftIndex, heckeValueProd j 1 ≠ 0)
    (h_inner : ∀ (j : D.LiftIndex) (ϑ : D.Twist) (x y : D.GoodForm (D.spaceW j)),
      inner ℂ (D.goodLift ϑ j x) (U j ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ x (untwistedComparison j (U j) y))
    (h_chain : ∀ ϑ : D.MFoldTwist, ((D.Θ ϑ).normDet : ℂ) ^ 2 =
      ((C * chainNormQRatioFactor D chainExponent ϑ : ℝ) : ℂ) ^ D.targetDim *
        ∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2)
    (ϑ : D.MFoldTwist) :
    chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U ϑ * D.targetLattice.volume ϑ =
      chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U 1 * D.targetLattice.volume 1 := by
  let s := Icc 1 D.m
  let jOf (a : ↥s) : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  let q (t : D.MFoldTwist) : ℂ := chainNormQRatioFactor D chainExponent t
  let V (t : D.MFoldTwist) : ℂ := ((D.Θ t).normDet : ℂ) ^ 2
  let R (t : D.MFoldTwist) (a : ↥s) : ℂ :=
    let j := jOf a
    let ϑ := t.powTwist j
    normalizedLiftVolumeReciprocal j ϑ (U j ϑ) (mainPairReciprocalAtVacuumPoint hq₂ y₀ j)
  let A (t : D.MFoldTwist) (a : ↥s) : ℂ :=
    ((D.goodLift (t.pow (jOf a)) (jOf a)).normDet : ℂ) ^ 2
  let K (a : ↥s) : ℂ :=
    let j := jOf a
    (untwistedComparison j (U j)).det *
      (∏ b ∈ (heckeMainIndices D).attach, mainPairReciprocalAtVacuumPoint hq₂ y₀ j b 1) ^
        (2 * D.targetDim)
  have h_factors (t : D.MFoldTwist) : V t = ((C : ℂ) * q t) ^ D.targetDim * ∏ a ∈ s.attach, A t a := by
    dsimp only [V]
    rw [h_chain t, Complex.ofReal_mul, ← s.prod_attach
      (fun j ↦ ((D.goodLift (t.pow j) j).normDet : ℂ) ^ 2)]
  have h_det (t : D.MFoldTwist) : V t ≠ 0 := by
    have h_inj : Function.Injective (D.Θ t) :=
      (D.lowerChainAtLevel_injective t).comp D.TargetForm.injective_subtype
    have h_norm : (D.Θ t).normDet ≠ 0 :=
      ((D.Θ t).normDet_ne_zero_tfae.out 5 1).mp h_inj
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h_norm)
  have h_stage (t : D.MFoldTwist) (a : ↥s) : R t a * A t a = K a :=
    let j := jOf a
    let v := t.powTwist j
    normalizedLiftVolumeReciprocal_mul_normDet_sq j
      (mainPairReciprocalAtVacuumPoint hq₂ y₀ j) (mainPairReciprocalAtVacuumPoint_mul_ratio hq₂ y₀ j)
      v (h_one j) (h_inner j v)
  simpa only [chainVolumeReciprocalAtVacuumPoint_eq, ProductFormula.TwistedLattice.volume,
    targetLattice,
    AutomorphicForm.LevelPlaces.twistedLatticeOfFreeLevels, s, q, V, R, jOf] using
    Finset.inv_pow_mul_prod_mul_eq_of_factorization s.attach (C : ℂ) D.targetDim
      q V R A K h_factors h_det (fun t a _ ↦ h_stage t a) ϑ 1

variable (hy₀ : Parameters.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (Weil.finVec y₀) ≠ 0)

include hy₀

open scoped ComplexOrder in
/-- A nonzero vacuum value ensures the reciprocal at the trivial twist is
nonzero. -/
lemma chainVolumeReciprocalAtVacuumPoint_one_ne_zero
    (h_pos : ∀ (j : D.LiftIndex) (y : D.GoodForm (D.spaceW j)),
      y ≠ 0 → 0 < inner ℂ y (untwistedComparison j (U j) y)) :
    chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U 1 ≠ 0 := by
  rw [chainVolumeReciprocalAtVacuumPoint_one]
  refine prod_ne_zero_iff.2 fun a _ ↦ ?_
  let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  let G := mainPairReciprocalAtVacuumPoint hq₂ y₀ j
  have h_prod : (∏ b ∈ (heckeMainIndices D).attach, G b 1) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun b _ ↦ ?_
    have hc := (mainPairTestCoefficient_spec (isMainPair_lowerPoint_exchangePair_none j b.2) hq₂ y₀ hy₀).1
    simp [G, mainPairReciprocalAtVacuumPoint, normalizedMainPairReciprocal_one_eq,
      untwistedNormMultiplier, hc]
  have h_ker : ker (untwistedComparison j (U j)) = ⊥ := by
    refine ker_eq_bot'.2 fun y hy ↦ by_contra fun hy_ne ↦ ?_
    simpa [hy] using h_pos j y hy_ne
  have h_det : (untwistedComparison j (U j)).det ≠ 0 :=
    fun h_zero ↦ (det_eq_zero_iff_ker_ne_bot.1 h_zero) h_ker
  have h_compression := MatrixAlgebra.normDet_sq_mul_det_compression (U j 1)
    (u := D.goodLift (1 : D.Twist) j) (by simp [singleLift_injective])
  have h_compression_ne := right_ne_zero_of_mul (h_compression.trans_ne h_det)
  rw [normalizedLiftVolumeReciprocal_eq, normalizedHeckeValueReciprocal_one]
  exact mul_ne_zero h_compression_ne (pow_ne_zero _ (pow_ne_zero _ h_prod))

/-- At the trivial twist, the archimedean bound is the sum of the bounds for
the stage reciprocals. -/
lemma norm_map_chainVolumeReciprocalAtVacuumPoint_one_le (σ : ℂ ≃+* ℂ)
    (h_orth : ∀ (j : D.LiftIndex) (z : (D.goodLift (1 : D.Twist) j).range),
      (D.descentPair (1 : D.Twist) j).IsOrthogonalToFalseLifts D.e₀
        (D.goodLift (1 : D.Twist) j).rangeᗮ (U j 1 z))
    (h_norm : ∀ (j : D.LiftIndex) (z : (D.goodLift (1 : D.Twist) j).range),
      (U j 1 z).normSqAt σ ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * z.1.normSqAt σ) :
    ‖σ (chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U 1)‖ ≤ exp (chainReciprocalArchLogBound D) := by
  let G j := mainPairReciprocalAtVacuumPoint hq₂ y₀ j
  have h_stage (j : D.LiftIndex) :
      ‖σ (normalizedLiftVolumeReciprocal j (1 : D.Twist) (U j 1) (G j))‖ ≤
        exp (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2) +
          D.k * (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
            2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)))) := by
    have h_det :
        ‖σ (MatrixAlgebra.compressToRange (D.goodLift (1 : D.Twist) j) (U j 1)).det‖ ≤
          exp (finrank ℂ (D.GoodForm (D.spaceW j)) * (3 * (D.f * D.m * D.b * D.logB ^ 2))) := by
      have h_inj : Function.Injective (D.goodLift (1 : D.Twist) j) := by
        simp [singleLift_injective]
      rw [exp_nat_mul, ← finrank_range_of_inj h_inj]
      obtain ⟨w, hw, hw_off⟩ :=
        (ThetaLift.Selmer.frequently_isSplit_notMem_places (D.descentPair (1 : D.Twist) j)).exists
      exact ThetaLift.DescentPair.norm_map_det_compressToRange_le
        (D.descentPair (1 : D.Twist) j) (D.goodLift (1 : D.Twist) j) (U j 1)
        hw hw_off D.isCentralProj_e₀
        (D.range_goodLift_le fun _ y _ _ hc h_mem ↦
          ⟨D.range_tupleIdem_le hc h_mem,
            D.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero (1 : D.Twist) hw hw_off y⟩)
        (h_orth j) σ (exp_pos _).le (h_norm j)
    have h_hecke := norm_map_normalizedHeckeValueReciprocal_one_le j σ (G := G j) fun a ↦
      let hp := isMainPair_lowerPoint_exchangePair_none j a.2
      norm_map_normalizedMainPairReciprocal_one_le hp (mainPairEmptyRow_hasEmptyRow hp)
        (mainPairTestCoefficient_spec hp hq₂ y₀ hy₀).2.1 σ
    have h := MatrixAlgebra.norm_map_det_compressToRange_mul_pow_le σ
      (D.goodLift (1 : D.Twist) j) (U j 1) (normalizedHeckeValueReciprocal j (G j) 1) h_det h_hecke
    simpa only [normalizedLiftVolumeReciprocal_eq, D.targetDim_eq_finrank_goodForm_spaceW j] using h
  have h := Finset.norm_map_inv_pow_mul_prod_le σ
    (Icc 1 D.m).attach (1 : ℂ) D.targetDim
    (fun a ↦
      let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
      normalizedLiftVolumeReciprocal j (1 : D.Twist) (U j 1) (G j))
    (b := 0) (by simp) (fun j _ ↦ h_stage ⟨j.1, mem_Icc.1 j.2⟩)
  rw [chainVolumeReciprocalAtVacuumPoint_one]
  simpa [Finset.sum_const, card_attach,
    Nat.card_Icc, nsmul_eq_mul, chainReciprocalArchLogBound, G] using h

/-- Evaluate the reciprocal at the good twist of coprime modulus supplied at
the finite place. The bound accounts for the stages and the chain scalar. -/
lemma norm_padic_chainVolumeReciprocalAtVacuumPoint_le (hq₂_ram : q₂.IsRamified)
    {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasPrimewiseTwistBounds θ D.regularRatioLogBound D.regularProjectionLogBound
      D.mainPairProjectionPairingLogBound) (ι : PrimePadicIso)
    (h_orth : ∀ j : D.LiftIndex,
      let ϑ := (θ ι).powTwist j
      ∀ z : (D.goodLift ϑ j).range,
        (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ (U j ϑ z))
    (h_integral : ∀ j : D.LiftIndex,
      let ϑ := (θ ι).powTwist j
      ∀ z : (D.goodLift ϑ j).range, (z : (D.descentPair ϑ j).FormV) ∈ IntegralForm ι.place →
        U j ϑ z ∈ IntegralForm ι.place) :
    Nat.Coprime ι.prime (θ ι).normQ ∧
      ‖ι.iso (chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U (θ ι))‖ ≤
        exp (chainReciprocalLocalLogBound D ι.prime) := by
  have h_ram (j : D.LiftIndex) (p : D.CriticalPair) (u : ℤˣ) (h : p.IsRamified) :
      ‖ι.iso (p.ratio ((θ ι).powTwist j) u)⁻¹‖ ≤ exp (D.regularRatioLogBound ι.prime) :=
    hθ.norm_inv_ratio_le ι j p u h
  have hq : ‖ι.iso (chainNormQRatioFactor D chainExponent (θ ι) : ℂ)⁻¹‖ ≤
      exp (D.m.choose 2 * (D.t * D.regularRatioLogBound ι.prime)) := by
    let s := (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m
    have h_point (ij : Σ _ : ℕ, ℕ) (hij : ij ∈ s) (k : ℕ) (hk : k ∈ Icc 1 D.t) :
        ‖ι.iso (((D.untwistedLiftChar ij.2 / D.untwistedLiftChar ij.1).lValueNormRatio
          ((θ ι).toAutChar ^ (ij.2 - ij.1)) {w | D.IsChosen w} (θ ι).Q k : ℂ)⁻¹)‖ ≤
          exp (D.regularRatioLogBound ι.prime) := by
      have ⟨h_lt, h_le⟩ := mem_Ioc.1 (mem_sigma.1 hij).2
      let j : D.LiftIndex := ⟨ij.2 - ij.1, by omega, by omega⟩
      let p := D.quotientPair j
      have hk' : k ∈ Set.Icc 1 p.z := mem_Icc.1 hk
      have h_add : ij.1 + (j : ℕ) = ij.2 := by dsimp [j]; omega
      have h_char : p.character = D.untwistedLiftChar ij.2 / D.untwistedLiftChar ij.1 := by
        simpa only [h_add] using quotientPair_character j ij.1
      simpa only [CriticalPair.ratio, CriticalPair.lowerPoint_character, p.lowerPoint_z_of_mem hk',
        h_char, MFoldTwist.powTwist, TameChar.pow, Units.val_one, zpow_one, j] using
        h_ram j (p.lowerPoint k) 1 (isRamified_quotientPair j)
    have h := AutChar.norm_padic_inv_mul_lValueNormRatioProd_le ι s (θ ι).toAutChar
      (fun ij ↦ D.untwistedLiftChar ij.2 / D.untwistedLiftChar ij.1) {w | D.IsChosen w} (θ ι).Q
      (fun ij ↦ ij.2 - ij.1) (fun _ ↦ D.t) chainExponent
      (fun _ _ ↦ D.regularRatioLogBound ι.prime) (hθ.coprime ι) h_point
    simpa only [chainNormQRatioFactor_eq, quotientRatio, TameChar.pow, TameChar.normQ, s, prod_sigma',
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, card_sigma_Ioc] using h
  let G j := mainPairReciprocalAtVacuumPoint hq₂ y₀ j
  have h_stage (j : D.LiftIndex) :
      let ϑ := (θ ι).powTwist j
      ‖ι.iso (normalizedLiftVolumeReciprocal j ϑ (U j ϑ) (G j))‖ ≤
        exp (liftReciprocalLocalLogBound D ι.prime) := by
    let ϑ := (θ ι).powTwist j
    obtain ⟨Λ, hΛ⟩ := (hθ.hasDenominatorsLe j ι).clearsProjection
    have h_det := ThetaLift.DescentPair.norm_padic_det_compressToRange_le
      (D.descentPair ϑ j) (D.goodLift ϑ j) (U j ϑ) ι.iso hΛ
      (h_integral j) (h_orth j)
    have h_inj : Function.Injective (D.goodLift ϑ j) := by simp [singleLift_injective]
    rw [finrank_range_of_inj h_inj, D.card_rowIndex] at h_det
    have h_hecke := norm_padic_normalizedHeckeValueReciprocal_le j ι ϑ (hθ.coprime ι) (G := G j)
      (fun a ↦
        let hp := isMainPair_lowerPoint_exchangePair_none j a.2
        norm_padic_normalizedMainPairReciprocal_le hp (mainPairEmptyRow_hasEmptyRow hp)
          hq₂ y₀ hy₀ ι ϑ (hθ.coprime ι) ((hθ.hasDenominatorsLe j ι).mainPair _ hp)
          (h_ram j q₂ 1 hq₂_ram))
      (fun b _ ↦ h_ram j ((exchangePair j b.1).lowerPoint b.2) (b.1.getD 1)
        (isRamified_lowerPoint_exchangePair j b.1 b.2))
    have h := MatrixAlgebra.norm_map_det_compressToRange_mul_pow_le ι.iso
      (D.goodLift ϑ j) (U j ϑ) (normalizedHeckeValueReciprocal j (G j) ϑ) h_det h_hecke
    simpa only [normalizedLiftVolumeReciprocal_eq, D.targetDim_eq_finrank_goodForm_spaceW j,
      liftReciprocalLocalLogBound, add_assoc, ϑ] using h
  have h := Finset.norm_map_inv_pow_mul_prod_le ι.iso
    (Icc 1 D.m).attach (chainNormQRatioFactor D chainExponent (θ ι) : ℂ) D.targetDim
    (fun a ↦
      let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
      let ϑ := (θ ι).powTwist j
      normalizedLiftVolumeReciprocal j ϑ (U j ϑ) (G j))
    (a := fun _ ↦ liftReciprocalLocalLogBound D ι.prime) hq
    (fun j _ ↦ h_stage ⟨j.1, mem_Icc.1 j.2⟩)
  refine ⟨hθ.coprime ι, ?_⟩
  simpa [chainVolumeReciprocalAtVacuumPoint_eq,
    Finset.sum_const, card_attach, Nat.card_Icc, nsmul_eq_mul, chainReciprocalLocalLogBound, G] using h

end VacuumPoint

end New.Data
