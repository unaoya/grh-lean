module

public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.ThetaLift.LowerRow.TargetLattice
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import AutomorphicTheory.ThetaLift.Chains.AuxiliaryLiftSpanning
public import New.ThetaLift.LowerRow.RowChain

/-!
# Integral twists and norm bounds for auxiliary forms
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

namespace New.Data

open Submodule Module Real Finset Fintype Matrix LevelPlaces.LevelForm LinearMap Space Rows Function

variable {P : Parameters} {D : Data P}

/-! ### Auxiliary forms -/

variable (D) in
/-- A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its
lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift
`D.Θ 1 y` has squared norm at most `exp B`. -/
structure IsAuxiliaryForm (γ : D.MFoldTwist → ℂ) (B : ℝ) (y : D.TargetForm) : Prop where
  /-- The form `γ ϑ • Θ_ϑ y` is integral at `ι : ℂ ≃ ℚ̄_p` whenever the norm `ϑ.normQ` of the
  modulus of `ϑ` is prime to `p = ι.1`. -/
  smul_lift_mem_integralForm (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ y ∈ IntegralForm ι.place
  /-- The conjugate of `Θ₁ y` by each automorphism `σ` of `ℂ` has squared norm at most
  `exp B`. -/
  normSqAt_lift_le (σ : ℂ ≃+* ℂ) : (D.Θ 1 y).normSqAt σ ≤ exp B

/-- The logarithmic bound for the conjugates of an auxiliary form's squared norm. -/
noncomputable def auxiliaryFormLogNormSqBound (D : Data P) : ℝ := D.x ^ 99 + D.x ^ 202 * D.b ^ 2

/-- The first-path scalar at a twist divided by its value at the trivial twist. -/
noncomputable def firstPathScalarRatio (scalar : D.MFoldTwist → ℂˣ) (ϑ : D.MFoldTwist) : ℂ :=
  (scalar ϑ : ℂ) / (scalar 1 : ℂ)

/-- The normalized first-path scalar is nonzero, is one at the trivial twist, and has the
prescribed modulus. Its auxiliary forms span the target space. The former
`exists_span_isAuxiliaryForm_eq_top` bundled the scalar and exponent into the spanning statement. -/
theorem span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer
    {scalar : D.MFoldTwist → ℂˣ} {e : ℤ} {β : ℂ}
    (h_modulus : D.HasAbsUpToNormPower (fun ϑ ↦ (scalar ϑ : ℂ))
      (∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j) e)
    (h_transfer : D.IsFirstPathPeriodTransfer scalar β) :
    (∀ ϑ : D.MFoldTwist, firstPathScalarRatio scalar ϑ ≠ 0) ∧
    firstPathScalarRatio scalar 1 = 1 ∧
    (∀ ϑ : D.MFoldTwist, ‖firstPathScalarRatio scalar ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) ∧
    span ℂ {y : D.TargetForm |
      D.IsAuxiliaryForm (firstPathScalarRatio scalar) D.auxiliaryFormLogNormSqBound y} = ⊤ := by
  -- Apply `D.goodProjTranslate 1`, a multiple of the projection to the target, to the spanning
  -- forms on `Y₀` with short lifts. The lifts stay integral, and the logarithms of their squared
  -- norms are at most `x ^ 99 + x ^ 202 b²`.
  set F : D.MFoldTwist → ℝ := ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j
  have hF (ϑ : D.MFoldTwist) :
      F ϑ = ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
    simp only [F, Finset.prod_apply]
  have hF_one : F 1 = 1 := by
    rw [hF]
    exact prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).apply_one
  have hF_nonneg (ϑ : D.MFoldTwist) : 0 ≤ F ϑ := by
    rw [hF]
    exact prod_nonneg fun i hi ↦ prod_nonneg fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).nonneg ϑ
  have he := h_modulus.norm_div_eq hF_one hF_nonneg (scalar 1).ne_zero
  have hγ_norm (ϑ : D.MFoldTwist) : ‖(scalar ϑ / scalar 1 : ℂ)‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
    rw [he, hF]
  refine ⟨fun ϑ ↦ div_ne_zero (scalar ϑ).ne_zero (scalar 1).ne_zero,
    div_self (scalar 1).ne_zero, hγ_norm, ?_⟩
  let ρ := D.principalRep (D.spaceY 0)
  let : Fintype D.chosenGL := Fintype.ofFinite _
  have h_translate (ϑ : D.MFoldTwist) (t : D.chosenGL)
      (z : D.PrincipalForm (D.spaceY 0)) (g : Gf D.E (D.Y D.m)) :
      D.lowerChainAtLevel ϑ (ρ t z) g =
        D.lowerChainAtLevel ϑ z (g * D.firstBlockLift ϑ t) := by
    unfold lowerChainAtLevel firstBlockLift
    apply ThetaLift.blockParabolicLevelLift_apply_firstBlock
  let r := D.transposedChainPeterssonMap D.gridRestrictionPoint
  let B := exp (D.x ^ 99 * D.b ^ 2)
  let C := exp (D.x ^ 200 * D.b ^ 2) * √B
  let short : Set (D.GridLevelForm D.m) :=
    {φ | IsIntegralAndWeylNormSqLe B ((D.gridSpace 0 true 0 D.m).toAlgForm (D.isHCParam_lastPathColumns true zero_le) φ.val)}
  have h_short : Submodule.span ℂ short = ⊤ := by
    have h_card : card (D.LastPathIndex true 0) ≤ 2 * D.n D.m := card_lastPathIndex_le true zero_le
    refine (D.gridSpace 0 true 0 D.m).span_isIntegralAndWeylNormSqLe_levelSpace
      (D.isHCParam_lastPathColumns true zero_le)
      (K := principalLevel (D.LastPathIndex true 0) D.gridLevelGen)
      (D.classAut_eq_bot_of_le_chosenLevel
        (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen) h_card)
      P.conductor_mem_differentIdeal (by grw [boxes_lastPathColumns_le_natB_mul true zero_le,
        h_card]) ?_
    grw [shortBasisConst, h_card]
    exact le_exp_of_log_le D.le_of_hasLogBound
  have h_r : Function.Surjective r := by
    have : Module.Finite ℂ (D.PrincipalForm (D.spaceY 0)) := D.finite_gridFormAtChosenLevel
    refine LinearMap.range_eq_top.1 ?_
    refine UnitaryGroups.Space.range_eq_top_of_petersson_restrictions r D.levelTransposedChain
      (fun x ↦ G.reindex (.refl (D.Y 0 ⊕ Unit)) D.gridSigns_true_zero.symm
        (G.sum (x, 1)) * (D.gridRestrictionPoint, 1)) ?_ ?_ ?_
    · intro φ
      obtain ⟨ψ, hψ, h_eq⟩ := D.gridLevelForm_eq_map_transposedChain.le φ.prop
      exact ⟨⟨ψ, hψ⟩, Subtype.ext h_eq⟩
    · intro φ y
      exact (D.transposedChainPeterssonMap_spec D.gridRestrictionPoint φ 1 y.val
        (levelSpace_anti (levelY_le_chosenLevel ..) y.prop)).trans
        (D.petersson_gridRestriction_eq_diagonalPeriodForm D.gridRestrictionPoint y.val
          (D.transposedChain 1 true 0 φ)).symm
    · intro y h_orth
      exact Subtype.ext (Subtype.ext (D.gridRestrictionPoint_spec y.val y.prop
        fun φ hφ ↦ h_orth ⟨φ, hφ⟩))
  have h_lastPathDatum : ∀ ϑ : D.MFoldTwist,
      ThetaLift.IsGridPathDatum
        (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
          (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
          (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
        (ThetaLift.gridPathDatumRootCountBound (TwoGridPath.last D.m)
          (vectorCountBound ϑ) (edgeMatrixCountBound ϑ ^ (2 * D.m)))
        (TwoGridPath.last D.m).edges (D.lastPathDatumFromFirst ϑ) := by
    obtain ⟨_, -, h_turns⟩ :=
      ThetaLift.exists_transfersGridPeriods_first_last_of_modulusNormPowers
        (admissible := fun ϑ Γ N Ψ ↦ ThetaLift.IsGridPathDatum
          (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
            (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
            (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
          (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) N Γ.edges Ψ)
        (period := gridPeriod) (twist := Prod.fst) (k := vectorCountBound)
        (q := fun ϑ : D.MFoldTwist ↦ ϑ.normQ) (f := fun s ↦ D.turnRatio s.1 s.2)
        (turn := ThetaLift.numberedGridTurnDatum (R := fun ϑ : D.MFoldTwist ↦ (gridModulus ϑ).ResidueRing)
          D.basisNumber D.t D.diagonalCorner
          (fun j ↦ ThetaLift.gridSquareEquivAt D.basisNumber D.t false j j)
          (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
            (gridLiftTamePart D.chiMLocal ϑ.tamePart)) D.columnLineChar)
        (fun ϑ ↦ by simp [prod_eq_zero_iff])
        (fun _ hs ↦ exists_transfersPeriods_of_turn (mem_range.1 (mem_product.1 hs).1)
          (mem_range.1 (mem_product.1 hs).2))
    intro ϑ
    rw [ThetaLift.gridPathDatumRootCountBound_last]
    exact (h_turns _ firstPathDatum isPathDatum_firstPathDatum).1 ϑ
  let Ξ (ϑ : D.MFoldTwist) (φ : D.GridLevelForm D.m) (g : Gf D.E (D.Y D.m))
      (v : D.DualVector) : ℂ :=
    lastPathPeriod (D.lastPathDatumFromFirst ϑ) (fun z ↦
      z.rec (Space.automorphicDeltaForm (D.spaceY D.m)
        (D.isHCParam_lastPathColumns false zero_le) (D.levelY ϑ D.m) g v) φ.val)
  have h_period : ThetaLift.IsLiftPeriodPairing
      (S := fun ϑ : D.MFoldTwist ↦ D.levelPlaces ϑ.toTameChar)
      (K := fun ϑ ↦ lastResidueLevel (D := D) ϑ.toTameChar)
      (χ := fun ϑ ↦ lastLevelChar (D := D) ϑ.toTameChar)
      r (fun ϑ ↦ D.lowerChainAtLevel ϑ) D.dualPairing (firstPathScalarRatio scalar)
      (ThetaLift.lowerChainPairingFactor (D.Y D.m) D.columnsY
        (ThetaLift.firstPathIntegralFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m D.Y β) (scalar 1)) Ξ := by
    intro ϑ φ g v
    exact D.dualPairing_eq_mul_lastPathPeriod h_transfer ϑ φ g v
  let N := ThetaLift.gridPathPeriodDenominator (TwoGridPath.last D.m)
    (branchingPairingDenominator (D.LastPathIndex true D.m)
      (D.lastPathColumns true) (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m)
      (D.M ^ D.natB) D.q₁ D.m) (fun _ ↦ D.liftDenominator)
  have h_denom (φ : D.GridLevelForm D.m) (hφ : φ ∈ short) (ϑ : D.MFoldTwist)
      (p : ℕ) [Fact p.Prime] (j : PadicPlace p) (hp : p.Coprime ϑ.normQ)
      (g : Gf D.E (D.Y D.m)) (hg : g ∈ integralAbove (D.Y D.m) p)
      (v : WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℤ) :
      N * Ξ ϑ φ g (Int.cast ∘ v) ∈
        embValRing (ι := j) := by
    let : PadicPlace p := j
    refine D.lastPathPeriodDenominator_spec.2.2 (h_lastPathDatum ϑ)
      (fixedByOuterLevels_lastPathConjDelta ϑ g _ φ) hp (Bool.forall_bool.2
        ⟨weylGauge_lastPathConjDelta_le_one ϑ g hg v, fun x ↦ ?_⟩)
    simpa only [mul_one] using hφ.1 p x
  have h_period_norm (φ : D.GridLevelForm D.m) (hφ : φ ∈ short) (σ : ℂ ≃+* ℂ)
      (g : Gf D.E (D.Y D.m)) (v : D.DualVector) :
      ‖σ (Ξ 1 φ g v)‖ ≤ C * √(weylNormSq (σ ∘ v)) := by
    dsimp only [C, Ξ]
    rw [mul_assoc, mul_comm (√B), ← mul_assoc]
    exact D.norm_lastPathPeriod_le (h_lastPathDatum 1)
      (fixedByOuterLevels_lastPathConjDelta 1 g v φ) σ
      (B := fun z ↦ if z then B else weylNormSq (σ ∘ v))
      (Bool.forall_bool.2 ⟨weylNormSq_lastPathConjDelta_le 1 g v σ, hφ.2 σ⟩)
  have h_bounds : ThetaLift.IsBoundedIntegralPeriodFamily 1 short N
      (fun _ ↦ C) (fun p ϑ ↦ p.Coprime ϑ.normQ) Ξ :=
    ⟨D.lastPathPeriodDenominator_spec.1, fun _ ↦ by positivity, h_denom, h_period_norm⟩
  have h_aux := ThetaLift.span_auxiliaryLifts_of_gridRestriction (H := D.chosenGL) (r := r)
    (γ := firstPathScalarRatio scalar)
    (L := fun ϑ : D.MFoldTwist ↦ D.lowerChainAtLevel ϑ) (t := fun ϑ ↦ D.firstBlockLift ϑ)
    h_r h_short (1 : D.MFoldTwist) (div_self (scalar 1).ne_zero)
    D.isDualPairing_dualPairing h_period h_bounds D.isCentralProj_e₀ h_translate
  have h_hook : (0 : ℝ) ≤ D.dualHook := by exact_mod_cast D.dualHook_pos.le
  have h_hook_bound : (D.dualHook : ℝ) * N *
      exp (D.x ^ 200 * D.b ^ 2) ≤ exp (D.x ^ 201 * D.b ^ 2) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left D.lastPathPeriodDenominator_spec.2.1 h_hook)
      (by positivity)).trans D.dualHook_mul_exp_le
  have h_short_norm :
      ((D.dualHook : ℝ) * N * C) ^ 2 ≤ exp (D.x ^ 202 * D.b ^ 2) := by
    calc
      _ ≤ (exp (D.x ^ 201 * D.b ^ 2) * √B) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        dsimp only [C]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h_hook_bound (sqrt_nonneg _)
      _ = exp (2 * D.x ^ 201 * D.b ^ 2 + D.x ^ 99 * D.b ^ 2) := by
        rw [mul_pow, sq_sqrt (by positivity), ← exp_nat_mul, Nat.cast_ofNat, ← mul_assoc, ← exp_add]
      _ ≤ _ := exp_le_exp.2 D.le_of_hasLogBound
  have h_class_factor (σ : ℂ ≃+* ℂ) :
      ThetaLift.scaledCentralProjectionClassFactor (H := D.chosenGL) D.e₀ (lastLevel (D := D) TameChar.one) σ ≤
        exp (D.x ^ 99) := by
    classical
    have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
      obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
      exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
    have h_class : (Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) : ℝ) ≤ exp (D.x ^ 30) :=
      D.card_stdClasses_le_exp (principalLevel_le_levelOf h_mem) (D.card_Y_le le_rfl)
    have h_sum : (∑ i : D.chosenGL, ‖σ (Nat.card D.chosenGL * D.e₀.coeff i)‖) ≤
        (Nat.card D.chosenGL : ℝ) ^ 2 := by
      simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← mul_sum, pow_two]
      exact mul_le_mul_of_nonneg_left (D.sum_norm_map_e₀_coeff_le_card σ Finset.univ) (by positivity)
    have h_scale : exp (D.x ^ 30) * Nat.card D.chosenGL ^ 4 ≤ exp (D.x ^ 99) := by
      grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
        le_exp_log D.chosenGroupOrder]
      exact D.le_of_hasLogBound D.lt_of_hasLogBound
    unfold ThetaLift.scaledCentralProjectionClassFactor
    calc
      _ ≤ exp (D.x ^ 30) * ((Nat.card D.chosenGL : ℝ) ^ 2) ^ 2 := by gcongr
      _ = exp (D.x ^ 30) * Nat.card D.chosenGL ^ 4 := by ring
      _ ≤ _ := h_scale
  refine eq_top_mono (span_mono ?_) h_aux
  rintro y ⟨h_int, h_size⟩
  refine ⟨h_int, fun σ ↦ ?_⟩
  calc
    _ ≤ _ := h_size σ
    _ ≤ exp (D.x ^ 99) * exp (D.x ^ 202 * D.b ^ 2) :=
      mul_le_mul (h_class_factor σ) h_short_norm (sq_nonneg _) (exp_nonneg _)
    _ = _ := by rw [auxiliaryFormLogNormSqBound, exp_add]

/-- The bound `2 * (D.m * D.m * (D.t * D.x₁))` on the prime sum of logarithmic
allowances for the inverse squared auxiliary-form scalar.
Formerly `auxiliaryScalarInverseNormSqHeightBound`. -/
noncomputable def auxiliaryScalarInverseNormSqLogBound (D : Data P) : ℝ :=
  2 * (D.m * D.m * (D.t * D.x₁))

end New.Data
