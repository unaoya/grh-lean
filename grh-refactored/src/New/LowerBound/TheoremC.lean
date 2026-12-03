module

public import New.LowerBound.AuxiliaryFormSpanning
public import New.LowerBound.ChainVolumeBounds
public import New.LowerBound.RegularFamily
public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.LowerBound.SingleLiftVolumeReciprocal
public import New.ThetaLift.LowerRow.TargetLattice
public import New.LowerBound.ChainDeterminants.TargetLatticeVolume
public import New.LowerBound.ChainDeterminants.RallisProductDeterminant
public import New.ThetaLift.LowerRow.RowChainLift
public import NumberTheory.ProductFormula.ProductFormula
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.ThetaLift.LowerRow.RowChain
public import New.NumberTheory.PrimeSums.PrimeSumRemainder

/-!
# Theorem C: normalized volumes of the lift chain

The chain reciprocal is formed from the comparison operators and a vacuum point
that are shared across the finite places. Auxiliary forms span the target and
their lifts satisfy the integrality and size bounds for the normalized first-path
scalar. The main inequality applies these bounds to a completed basis.

## Relation to the literature

Source: undetermined. The bounds use the normalized Rallis determinants and
the first-path period formula.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil
open New.Rows

@[expose] public section

namespace New.Data

open AutChar Finset Module Real Submodule LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

/-- The primewise bound for the inverse squared norm of the first path scalar. -/
noncomputable def auxiliaryScalarInverseLocalLogBound (D : Data P) (p : ℕ) : ℝ :=
  2 * (D.m * D.m * (D.t * D.regularRatioLogBound p))

/-- Sum the primewise allowances for the inverse auxiliary scalar. -/
lemma sum_auxiliaryScalarInverseLocalLogBound_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, auxiliaryScalarInverseLocalLogBound D p ≤ D.auxiliaryScalarInverseNormSqLogBound := by
  have h_ratio := (D.sum_regularRatioLogBound_le T hT).trans D.regularRatioLogSumBound_le_x₁
  simp only [auxiliaryScalarInverseLocalLogBound, auxiliaryScalarInverseNormSqLogBound, ← mul_sum]
  gcongr

open scoped ComplexOrder in
/-- The normalized reciprocal is obtained from the same comparison data at
every twist. Its archimedean and finite estimates use the chain log bounds. -/
theorem exists_normalizedChainVolume_at_goodTwists
    (h_target : finrank ℂ D.TargetForm ≠ 0)
    {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasPrimewiseTwistBounds θ D.regularRatioLogBound D.regularProjectionLogBound
      D.mainPairProjectionPairingLogBound) :
    ∃ F : D.MFoldTwist → ℂ,
      (∀ ϑ, F ϑ * D.targetLattice.volume ϑ = F 1 * D.targetLattice.volume 1) ∧
      F 1 ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ (F 1)‖ ≤ exp (chainReciprocalArchLogBound D)) ∧
      ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (θ ι).normQ ∧
        ‖ι.iso (F (θ ι))‖ ≤ exp (chainReciprocalLocalLogBound D ι.prime) := by
  -- Use the same bases, gluing lattices and vacuum point for all finite places.
  obtain ⟨bases, h_bases⟩ := D.exists_shortRowBases
  have h_gluing (j : D.LiftIndex) :
      ∃ L : GluingLattices j, ∀ s, (splittingV j 1).IsGlued s (L s) := exists_gluingLattices j
  choose L hL using h_gluing
  let U (j : D.LiftIndex) := comparisonOp (bases := bases) j (L j)
  have h_source (j : D.LiftIndex) : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0 :=
    (D.targetDim_eq_finrank_goodForm_spaceW j).symm.trans_ne h_target
  have h_pairing (j : D.LiftIndex) :
      heckeValueProd j 1 ≠ 0 ∧
      (∀ y : D.GoodForm (D.spaceW j), y ≠ 0 → 0 < inner ℂ y (untwistedComparison j (U j) y)) ∧
      ∀ (ϑ : D.Twist) (x y : D.GoodForm (D.spaceW j)),
        inner ℂ (D.goodLift ϑ j x) (U j ϑ (D.goodLift ϑ j y)) =
          heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ x (untwistedComparison j (U j) y) :=
    comparisonOp_pairing (D := D) bases j (h_source j) (L j) (hL j)
  have h_orth (j : D.LiftIndex) (ϑ : D.Twist) (z : (D.goodLift ϑ j).range) :
      (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ (U j ϑ z) :=
    comparisonOp_isOrthogonalToFalseLifts (D := D) bases j (h_source j) (L j) (hL j) ϑ z
  have h_norm (j : D.LiftIndex) (σ : ℂ ≃+* ℂ) (z : (D.goodLift (1 : D.Twist) j).range) :
      (U j 1 z).normSqAt σ ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * z.1.normSqAt σ :=
    normSqAt_comparisonOp_le (D := D) bases h_bases j (L j) z σ
  have h_integral (ι : PrimePadicIso) (j : D.LiftIndex) :
      let ϑ := (θ ι).powTwist j
      ∀ z : (D.goodLift ϑ j).range, (z : (D.descentPair ϑ j).FormV) ∈ IntegralForm ι.place →
        U j ϑ z ∈ IntegralForm ι.place := by
    intro ϑ z hz
    exact comparisonOp_mem_integralForm (D := D) bases h_bases (j := j) (ϑ := ϑ)
      (L j) (hL j) ι.place (hθ.coprime ι) hz
  obtain ⟨y₀, hy₀⟩ := Parameters.exists_intVacuum_ne_zero (V := ThetaFunction.V₁₂ P D.towerExp)
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : Fintype.card (Fin 4) ≤ D.t :=
    (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  let χ : tameChars D.finite_isChosen.toFinset := ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  let q₂ := D.emptyRowPair (Fin 4) (by simp) h_four_le χ
  obtain ⟨hχ₂, hq₂⟩ :
      (rankTwist q₂.character (Fin 4) = D.chiM ∧ q₂.tamePart = D.chiMLocal) ∧
      q₂.HasEmptyRow (Fin 4) := D.emptyRowPair_spec _ _ h_four_le (by simp) χ
  have hq₂_ram : q₂.IsRamified := by
    have hm := D.ten_thousand_le_m
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  let chainExponent := ThetaLift.chainModulusExponent D.m D.t D.lastLevelIndexExponent
  let C := ThetaLift.chainDeterminantFactor (Icc 1 D.m) (D.Θ 1)
    (fun j ↦ D.goodLift ((1 : D.MFoldTwist).pow j) j)
  have h_chain :=
    (D.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero h_target).2
  let F := chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U
  have hF := chainVolumeReciprocalAtVacuumPoint_mul_volume hq₂ y₀ chainExponent
    (U := U) (fun j ↦ (h_pairing j).1) (fun j ↦ (h_pairing j).2.2)
    (C := C) (by simpa only [chainNormQRatioFactor_eq] using h_chain)
  have hF_ne : F 1 ≠ 0 :=
    chainVolumeReciprocalAtVacuumPoint_one_ne_zero hq₂ y₀ chainExponent
      (U := U) hy₀ (fun j ↦ (h_pairing j).2.1)
  have hF_arch (σ : ℂ ≃+* ℂ) : ‖σ (F 1)‖ ≤ exp (chainReciprocalArchLogBound D) :=
    norm_map_chainVolumeReciprocalAtVacuumPoint_one_le hq₂ y₀ chainExponent (U := U) hy₀ σ
      (fun j ↦ h_orth j 1) (fun j ↦ h_norm j σ)
  refine ⟨F, hF, hF_ne, hF_arch, fun ι ↦ ?_⟩
  exact norm_padic_chainVolumeReciprocalAtVacuumPoint_le hq₂ y₀ chainExponent (U := U) hy₀ hq₂_ram hθ ι
    (fun j ↦ h_orth j ((θ ι).powTwist j)) (h_integral ι)

/-- Bound the inverse squared modulus of a first-path scalar ratio by its
turn ratios at a twist of coprime modulus. -/
lemma norm_padic_inv_sq_le_of_norm_eq_turnRatio
    {γ : D.MFoldTwist → ℂ} {k : ℤ}
    (hγ_norm : ∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (k / 2 : ℝ) *
      ∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j ϑ)
    {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasCoprimeModuliAndInverseRatioBounds θ D.regularRatioLogBound) (ι : PrimePadicIso) :
    ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ exp (auxiliaryScalarInverseLocalLogBound D ι.prime) := by
  have h_point (ij : ℕ × ℕ) (hij : ij ∈ range D.m ×ˢ range D.m) (z : ℕ) (hz : z ∈ Icc 1 D.t) :
      ‖ι.iso (((D.untwistedLiftChar (ij.1 + 1) * D.untwistedLiftChar (ij.2 + 1)).lValueNormRatio
        ((θ ι).toAutChar ^ (ij.2 + 1)) {w | D.IsChosen w} (θ ι).Q z : ℂ)⁻¹)‖ ≤
        exp (D.regularRatioLogBound ι.prime) := by
    have hi := mem_range.1 (mem_product.1 hij).1
    have hj := mem_range.1 (mem_product.1 hij).2
    let j : D.LiftIndex := ⟨ij.2 + 1, by omega, by omega⟩
    let p := squarePair (D := D) hi hj
    have hz' : z ∈ Set.Icc 1 p.z := mem_Icc.1 hz
    have h_char : p.character = D.untwistedLiftChar (ij.1 + 1) * D.untwistedLiftChar (ij.2 + 1) :=
      rfl
    simpa only [CriticalPair.ratio, CriticalPair.lowerPoint_character, p.lowerPoint_z_of_mem hz',
      h_char, MFoldTwist.powTwist, TameChar.pow, Units.val_one, zpow_one, j] using
      hθ.norm_inv_ratio_le ι j (p.lowerPoint z) 1 (isRamified_squarePair hi hj)
  have h := AutChar.norm_padic_inv_mul_lValueNormRatioProd_le ι
    (range D.m ×ˢ range D.m) (θ ι).toAutChar
    (fun ij ↦ D.untwistedLiftChar (ij.1 + 1) * D.untwistedLiftChar (ij.2 + 1))
    {w | D.IsChosen w} (θ ι).Q (fun ij ↦ ij.2 + 1) (fun _ ↦ D.t) k
    (fun _ _ ↦ D.regularRatioLogBound ι.prime) (hθ.coprime ι) h_point
  have hγ_inv : ‖ι.iso (‖γ (θ ι)‖ : ℂ)⁻¹‖ ≤
      exp (D.m * D.m * (D.t * D.regularRatioLogBound ι.prime)) := by
    simpa only [hγ_norm, turnRatio, TameChar.pow, TameChar.normQ, prod_product, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, card_product, card_range, Nat.cast_mul] using h
  rw [← inv_pow, map_pow, norm_pow, auxiliaryScalarInverseLocalLogBound]
  calc
    _ ≤ exp (D.m * D.m * (D.t * D.regularRatioLogBound ι.prime)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hγ_inv 2
    _ = _ := by rw [← exp_nat_mul]; norm_num

/-- The normalized first-path scalar gives a spanning set of auxiliary forms.
Its inverse squared modulus is bounded at each of the supplied good twists. -/
theorem exists_spanningAuxiliaryForms_at_goodTwists
    {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasCoprimeModuliAndInverseRatioBounds θ D.regularRatioLogBound) :
    ∃ γ : D.MFoldTwist → ℂ,
      (∀ ϑ, γ ϑ ≠ 0) ∧
      span ℂ {z : D.TargetForm | D.IsAuxiliaryForm γ D.auxiliaryFormLogNormSqBound z} = ⊤ ∧
      ∀ ι : PrimePadicIso, ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤
        exp (auxiliaryScalarInverseLocalLogBound D ι.prime) := by
  obtain ⟨scalar, ⟨e, h_modulus⟩, β, h_transfer⟩ := D.exists_firstPathPeriodTransfer
  obtain ⟨hγ_ne, -, hγ_norm, h_span⟩ :=
    span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer h_modulus h_transfer
  exact ⟨firstPathScalarRatio scalar, hγ_ne, h_span,
    norm_padic_inv_sq_le_of_norm_eq_turnRatio (k := e) hγ_norm hθ⟩

end New.Data
