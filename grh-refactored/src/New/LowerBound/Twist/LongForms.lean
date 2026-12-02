module

public import New.GoodTwists.FitTwistsExist
public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.LowerBound.ComparisonHeights.LiftVolumeHeight
public import New.ThetaLift.TargetLattice
public import New.LowerBound.Twist.TargetLatticeVolume
public import New.LowerBound.Chain.ChainDeterminant
public import New.ThetaLift.Chain.RowChainLift
public import New.Lattice.TwistedLattice
public import New.ThetaLift.GoodProjectionLifts
public import New.AutomorphicForm.GoodProjection
public import New.ThetaLift.RowChain
public import New.NumberTheory.Size.PrimeSumRemainder

/-!
# Theorem C: a lower bound for covolume and signed index

Theorem C (`New.Data.integral_forms_long_of_signedIndexAtLe`) bounds the covolume plus twice the
signed index of a family that spans almost all of the target. The bound follows from
`New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe` with four inputs:
auxiliary forms that complete a family to a basis, a family of twists `ξ_ι`, the injectivity of the
lifts `Θ_ξ`, and the height of `Z(1) / Z(ξ_ι)`.

In comments, `d` is the dimension `D.targetDim` of the target `D.TargetForm`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.liftDeterminant ξ j` is `Z_j(ξ ^ j)`,
  the same determinant for the `j`-th single lift.
* `HeightLe c y`: the family `y` of complex numbers, one for each pair `ι` of a prime `p` and an
  isomorphism `ℂ ≃ ℚ̄_p` (`PrimePadicIso`), has height at most `c`.
* `D.HasSmallRatios θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and inverse ratios of Hecke values of height at most `x₁`.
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

variable (D) in
/-- **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists
`ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to
the power `e / 2` times the numbers `D.turnRatio i j ϑ` for `0 ≤ i, j < m`, and the space
`D.TargetForm` is spanned by the forms `y` that are auxiliary for `γ`: each lift `γ ϑ • D.Θ ϑ y` is
integral at the primes not dividing `ϑ.normQ`, and every conjugate of `D.Θ 1 y` has squared norm at
most `exp D.auxiliaryFormLogNormSqBound`. -/
theorem exists_span_isAuxiliaryForm_eq_top :
    ∃ (e : ℤ) (γ : D.MFoldTwist → ℂ),
      (∀ ϑ : D.MFoldTwist, γ ϑ ≠ 0) ∧
      γ 1 = 1 ∧
      (∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) ∧
      span ℂ {y : D.TargetForm | D.IsAuxiliaryForm γ D.auxiliaryFormLogNormSqBound y} = ⊤ := by
  -- Apply `D.goodProjTranslate 1`, a multiple of the projection to the target, to the spanning
  -- forms on `Y₀` with short lifts. The lifts stay integral, and the logarithms of their squared
  -- norms are at most `x ^ 99 + x ^ 202 b²`.
  obtain ⟨scalar, ⟨e, h_modulus⟩, β, h_transfer⟩ := D.exists_firstPathPeriodTransfer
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
  refine ⟨e, fun ϑ ↦ scalar ϑ / scalar 1,
    fun ϑ ↦ div_ne_zero (scalar ϑ).ne_zero (scalar 1).ne_zero, div_self (scalar 1).ne_zero,
    hγ_norm, ?_⟩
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
lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (D.m * D.m * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j (θ ι) : ℝ) : ℂ)⁻¹ := by
  refine (hθ.heightLe_inv_rpow_mul_prod e isRamifiedRatio_turnRatio_of_mem).mono
    (le_of_eq (by simp)) fun ι ↦ le_of_eq ?_
  rw [prod_product]

/-- The height bound for the inverse squared norm of the auxiliary-form scalar. -/
noncomputable def auxiliaryScalarInverseNormSqHeightBound (D : Data P) : ℝ :=
  2 * (D.m * D.m * (D.t * D.x₁))

/-! ### The inverse ratio -/

variable (D) in
/-- The inverted factorisation of the Gram determinant `D.chainDeterminant ϑ` of the lift `D.Θ ϑ`:
for an integer `e` independent of the `m`-fold twist `ϑ`, the quotient
`D.chainDeterminant 1 / D.chainDeterminant ϑ` is the product of the same quotients for the Gram
determinants `D.liftDeterminant` of the single lifts, times the `D.targetDim`-th power of the
inverse of a scalar. The scalar is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2`,
times the numbers `D.quotientRatio i j ϑ` for `1 ≤ i < j ≤ m`, each the product of `D.t` ratios of
Hecke L-values of the character `D.untwistedLiftChar j / D.untwistedLiftChar i` at `ϑ ^ (j - i)`;
the characters `D.untwistedLiftChar j` of `U(1)(𝔸)` are those of the lifts at the trivial twist. -/
lemma exists_chainDeterminant_one_div_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant 1 / D.chainDeterminant ϑ =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹ ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant ϑ j := by
  obtain ⟨e, h_ratio⟩ := D.exists_div_chainDeterminant_one_eq
  refine ⟨e, fun ϑ ↦ ?_⟩
  rw [← inv_div, h_ratio ϑ, mul_inv, inv_pow, ← prod_inv_distrib]
  simp only [inv_div]

/-- The height of the scalar in the chain determinant ratio, before raising it to the
target dimension. There are `m.choose 2` pairs and at most `t` factors per pair. -/
noncomputable def chainDeterminantRatioScalarLogBound (D : Data P) : ℝ :=
  (D.m.choose 2 : ℝ) * (D.t * D.x₁)

/-- **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each
`ι : ℂ ≃ ℚ̄_p`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family
`D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quotients of Gram determinants of the `j`-th
single lift has height at most `d (D.liftDeterminantRatioLogError - k D.directionAmount)`.
The chain bound adds the height of the scalar and the bounds for the `m` single lifts. -/
lemma heightLe_chainDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.liftDeterminantRatioLogError - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
    HeightLe (D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound -
      D.mainAmount))
      fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι) := by
  -- Add the heights of the factors of `Z(1) / Z(ξ_ι)`.
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  -- For each of the `m.choose 2` pairs, there are `t` inverse ratios of Hecke values.
  have h_scalar : HeightLe D.chainDeterminantRatioScalarLogBound
      fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹ :=
    hθ.heightLe_inv_rpow_mul_prod_quotientRatio_choose_two e
  -- The `m` bounds for the single lifts add up, as `m k D.directionAmount = D.mainAmount`.
  have h_lifts : HeightLe (D.targetDim * (D.m * D.liftDeterminantRatioLogError - D.mainAmount))
      (∏ j ∈ Icc 1 D.m, fun ι : PrimePadicIso ↦
        D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) := by
    refine (HeightLe.prod h_single).mono (le_of_eq ?_) fun _ ↦ le_rfl
    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mainAmount]
    ring
  refine ((h_scalar.pow D.targetDim).mul h_lifts).mono (le_of_eq (by ring)) fun ι ↦ le_of_eq ?_
  rw [h_factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]

/-! ### The lower bound -/

/-- Theorem C with a signed local index. The prime-weighted bounds for the carrying matrices
sum to at most `δ` on finite sets of primes containing `S`. The lower bound for `c + 2 δ`
includes the individual lift determinant errors, the scalar in the chain determinant and
the norm and denominator bounds of the forms that complete the family to a basis.
In the former version `integral_forms_long`, the word “long” meant that the covolume and twice
the index have a lower bound. -/
theorem integral_forms_long_of_signedIndexAtLe {n : ℕ} {y : Fin n → D.TargetForm} {δ c : ℝ}
    (hy : LinearIndependent ℂ y)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (he : ∀ ι : PrimePadicIso, D.targetLattice.SignedIndexAtLe ι y (e ι.prime))
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ δ)
    (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount -
      (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound)) ≤
      c + 2 * δ + ((D.targetDim : ℝ) - n) *
        (D.auxiliaryFormLogNormSqBound + D.auxiliaryScalarInverseNormSqHeightBound) := by
  -- Complete `y` to a basis by auxiliary forms `z` and take a twist for each prime.
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily D
  obtain ⟨twistExponents, γ, hγ_ne, -, hγ_norm, h_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  obtain ⟨n', z, hz, h_indep, h_card⟩ := exists_extend_basis_of_span_eq_top hy h_span
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ D.auxiliaryFormLogNormSqBound (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ IntegralForm ι.place :=
    (hz_aux i).smul_lift_mem_integralForm ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp D.auxiliaryFormLogNormSqBound :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  -- `|γ| ^ (-2)` is a power of `Nm Q` times `2 m² t` inverse ratios of Hecke values.
  have h_scalar : HeightLe D.auxiliaryScalarInverseNormSqHeightBound
      fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    refine ((hθ.heightLe_inv_rpow_mul_prod_turnRatio twistExponents).pow 2).mono le_rfl
      fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  have h_volume : HeightLe (D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound -
      D.mainAmount))
      fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι) := by
    simp only [volume_targetLattice]
    exact heightLe_chainDeterminant_one_div hθ.toHasSmallRatios fun j hj ↦
      heightLe_liftDeterminant_ratio hθ ⟨j, mem_Icc.1 hj⟩
  have h_nonneg : 0 ≤ c + 2 * δ + n' * (D.auxiliaryFormLogNormSqBound + D.auxiliaryScalarInverseNormSqHeightBound) +
      D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound -
      D.mainAmount) :=
    TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe injective_lift_targetLattice
      h_indep h_card hθ.coprime hc S hS he he_sum hγ_ne hz_int hz_short h_scalar h_volume
  have h_dim : (D.targetDim : ℝ) = n + n' := by exact_mod_cast h_card
  have h_missing : (D.targetDim : ℝ) - n = n' := by linarith
  rw [h_missing]
  linarith

end New.Data
