module

public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.ThetaLift.LowerRow.TargetLattice
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.ThetaLift.LowerRow.RowChain

/-!
# Integral twists and norm bounds for auxiliary forms
-/

@[expose] public section

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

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
  have h_span := D.span_short_lifts_eq_top h_transfer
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
  -- The projection is onto, so it maps a spanning set to a spanning set.
  have h_onto : Submodule.map (D.goodProjTranslate 1) ⊤ = ⊤ := by
    simp [range_smul, NeZero.ne, End.one_eq_id]
  rw [← h_span, ← span_image] at h_onto
  refine eq_top_mono (span_mono ?_) h_onto
  rintro _ ⟨ψ, ⟨h_int, h_short⟩, rfl⟩
  refine ⟨fun ι ϑ hϑ ↦ ?_, fun σ ↦ ?_⟩
  · exact goodProjTranslate_mem_integralForm ι.place (h_int ϑ ι.1 ι.place hϑ) 1
  · exact normSqAt_goodProjTranslate_le (h_short σ)

/-- Let `ξ_ι = θ ι` be a family of `m`-fold twists, one for each `ι : ℂ ≃ ℚ̄_p`. Assume the family
has small ratios: `Nm Q(ξ_ι) = (θ ι).normQ` is prime to `p`, and the inverse ratios of Hecke
L-values have height at most `x₁`. Let `e` be an integer. Then the inverse of the product of
`Nm Q(ξ_ι) ^ (e / 2)` and the `m²` numbers `D.turnRatio i j ξ_ι` (for `i, j < m`) has height at most
`m² t x₁`. -/
lemma HasCoprimeModuliAndInverseRatioBounds.heightLe_inv_rpow_mul_prod_turnRatio {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasCoprimeModuliAndInverseRatioBounds θ D.regularRatioLogBound) (e : ℤ) :
    HeightLe (D.m * D.m * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j (θ ι) : ℝ) : ℂ)⁻¹ := by
  refine (hθ.heightLe_inv_rpow_mul_prod e isRamifiedRatio_turnRatio_of_mem).mono
    (le_of_eq (by simp)) fun ι ↦ le_of_eq ?_
  rw [prod_product]

/-- The height bound for the inverse squared norm of the auxiliary-form scalar. -/
noncomputable def auxiliaryScalarInverseNormSqHeightBound (D : Data P) : ℝ :=
  2 * (D.m * D.m * (D.t * D.x₁))

end New.Data
