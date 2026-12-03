module

public import New.LowerBound.AuxiliaryFormSpanning
public import New.LowerBound.ChainVolumeReciprocal
public import New.LowerBound.RegularFamily
public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.LowerBound.SingleLiftVolumeReciprocal
public import New.ThetaLift.LowerRow.TargetLattice
public import New.LowerBound.ChainDeterminants.TargetLatticeVolume
public import New.LowerBound.ChainDeterminants.RallisProductDeterminant
public import New.ThetaLift.LowerRow.RowChainLift
public import NumberTheory.ProductFormula.ProductFormula
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.ThetaLift.LowerRow.RowChain
public import New.NumberTheory.PrimeSums.PrimeSumRemainder

/-!
# Theorem C: a lower bound for covolume and signed index

Theorem C (`New.Data.integral_forms_long_of_targetIndexNorm_le`) gives a lower bound for the
covolume plus twice the prime-weighted minor exponents of a family. Complete the family to a basis
using auxiliary forms. Apply the product formula to the product of the trivial-twist Gram
determinant and the trivial-twist value of the normalized reciprocal `F`. The equality
`F(ξ) Z(ξ) = F(1) Z(1)` gives the finite-place bound at a twist of coprime modulus.

In comments, `d` is the dimension `D.targetDim` of the target `D.TargetForm`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.singleLiftDeterminant χ j` is `Z_j(χ)`,
  the same determinant for the `j`-th single lift.
* `D.HasCoprimeModuliAndInverseRatioBounds θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and primewise bounds for the inverse ratios of Hecke values.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open ProductFormula

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap AutChar Rows

variable {P : Parameters} {D : Data P}

/-! ### The lower bound -/

/-- The archimedean estimate for the chain reciprocal, before the jet terms are
combined with the finite prime sums. -/
private noncomputable def chainReciprocalArchExponent (D : Data P) : ℝ :=
  D.m * (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2) +
    D.k * (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
      2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))))

/-- The primewise bound for a single normalized lift volume reciprocal. -/
private noncomputable def liftReciprocalLocalExponent (D : Data P) (p : ℕ) : ℝ :=
  D.targetDim * (D.r * D.regularProjectionLogBound p +
    D.k * (D.mainPairProjectionPairingLogBound p + 2 * D.regularRatioLogBound p +
      2 * (D.localPrimeSumTotal p * log p)) + 10 * D.m * D.regularRatioLogBound p)

/-- The primewise bound for the chain reciprocal, including its ratio factor. -/
private noncomputable def chainReciprocalLocalExponent (D : Data P) (p : ℕ) : ℝ :=
  D.targetDim * (D.m.choose 2 * (D.t * D.regularRatioLogBound p)) +
    D.m * liftReciprocalLocalExponent D p

/-- The primewise bound for the inverse squared norm of the first path scalar. -/
private noncomputable def auxiliaryScalarLocalExponent (D : Data P) (p : ℕ) : ℝ :=
  2 * (D.m * D.m * (D.t * D.regularRatioLogBound p))

private lemma sum_auxiliaryScalarLocalExponent_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, auxiliaryScalarLocalExponent D p ≤ D.auxiliaryScalarInverseNormSqLogBound := by
  have h_ratio := (D.sum_regularRatioLogBound_le T hT).trans D.regularRatioLogSumBound_le_x₁
  simp only [auxiliaryScalarLocalExponent, auxiliaryScalarInverseNormSqLogBound, ← mul_sum]
  gcongr

/-- Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. -/
private lemma chainReciprocalExponent_add_sum_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    chainReciprocalArchExponent D + ∑ p ∈ T, chainReciprocalLocalExponent D p ≤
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
    _ ≤ chainReciprocalArchExponent D +
        (D.targetDim * (D.m.choose 2 * (D.t * D.x₁)) +
          D.m * (D.targetDim * (D.r * D.projectionDenominatorLogBudget +
            D.k * (D.projectionDenominatorLogBudget + 2 * D.x₁ +
              ∑ τ : D.Φ, D.primeSum (D.weight τ) τ) + 10 * D.m * D.x₁))) := by
      simp only [chainReciprocalLocalExponent, liftReciprocalLocalExponent, sum_add_distrib, ← mul_sum]
      gcongr
    _ = _ := by
      simp only [chainReciprocalArchExponent, chainDeterminantRatioScalarLogBound,
        liftDeterminantRatioLogError, mainPairInverseRatioLogError, mainAmount, directionAmount,
        sum_sub_distrib]
      ring

/-- Theorem C. For a linearly independent family of length `n`, suppose the coordinates
define the target lattice at each allowed twist and its full-family minor norm is bounded
by `p ^ e p`. Suppose the conjugate Gram determinants have norm at most `exp c` and
`∑ p ∈ U, e p * log p ≤ δ` holds on
every finite prime set `U` containing `S`. Then the target dimension times the main amount
after the lift and chain errors is at most `c + 2 * δ` plus the codimension times the sum
of the auxiliary form norm and inverse scalar log bounds. -/
theorem integral_forms_long_of_targetIndexNorm_le {n : ℕ} {y : Fin n → D.TargetForm} {δ c : ℝ}
    (hy : LinearIndependent ℂ y)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {J : D.MFoldTwist → Nat.Primes → Type} [∀ ϑ p, Fintype (J ϑ p)]
    (coords : ∀ ϑ p, D.targetLattice.Space ϑ →ₗ[ℂ] J ϑ p → ℂ)
    (h_coords : ∀ (ι : PrimePadicIso) (ϑ : D.MFoldTwist), Nat.Coprime ι.prime ϑ.normQ →
      coordinateLattice ι (coords ϑ ι.prime) = D.targetLattice.lattice ϑ ι)
    (he : ∀ (ι : PrimePadicIso) (ϑ : D.MFoldTwist), Nat.Coprime ι.prime ϑ.normQ →
      (D.targetIndexNorm ι ϑ (coords ϑ ι.prime) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ δ)
    (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount -
      (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound)) ≤
      c + 2 * δ + ((D.targetDim : ℝ) - n) *
        (D.auxiliaryFormLogNormSqBound + D.auxiliaryScalarInverseNormSqLogBound) := by
  -- Complete `y` to a basis by auxiliary forms `z` and take a twist for each prime.
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily D
  obtain ⟨scalar, ⟨twistExponents, h_modulus⟩, β, h_transfer⟩ := D.exists_firstPathPeriodTransfer
  let γ := firstPathScalarRatio scalar
  obtain ⟨hγ_ne, -, hγ_norm, h_span⟩ :=
    span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer h_modulus h_transfer
  obtain ⟨n', z, hz, h_indep, h_card⟩ := exists_extend_basis_of_span_eq_top hy h_span
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ D.auxiliaryFormLogNormSqBound (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ IntegralForm ι.place :=
    (hz_aux i).smul_lift_mem_integralForm ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp D.auxiliaryFormLogNormSqBound :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  -- Use the same bases, gluing lattices and vacuum point for all finite places.
  obtain ⟨bases, h_bases⟩ := D.exists_shortRowBases
  have h_gluing (j : D.LiftIndex) :
      ∃ L : GluingLattices j, ∀ s, (splittingV j 1).IsGlued s (L s) := exists_gluingLattices j
  choose L hL using h_gluing
  let U (j : D.LiftIndex) := comparisonOp (bases := bases) j (L j)
  have hU (j : D.LiftIndex) : IsComparisonOperator j (U j) :=
    isComparisonOperator_comparisonOp (bases := bases) (h_bases := h_bases) j (L j) (hL j)
  obtain ⟨y₀, hy₀⟩ := Parameters.exists_intVacuum_ne_zero (V := D.twelveSpace)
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
  have hp (j : D.LiftIndex) (a : ↥(heckeMainIndices D)) : (heckeMainPair j a).IsMainPair j :=
    (heckeValueRatioFactors_spec j).2.2.1 a a.2
  let G (j : D.LiftIndex) (a : ↥(heckeMainIndices D)) :=
    normalizedMainPairReciprocal (hp j a) (mainPairEmptyRow_hasEmptyRow (hp j a))
      (mainPairTestCoefficient (hp j a) hq₂ y₀)
  have hG (j : D.LiftIndex) (a : ↥(heckeMainIndices D)) (ϑ : D.Twist) :
      G j a ϑ * (heckeMainPair j a).ratio ϑ = G j a 1 :=
    normalizedMainPairReciprocal_mul_ratio (hp j a) (mainPairEmptyRow_hasEmptyRow (hp j a)) _ ϑ
  have hG_ne (j : D.LiftIndex) (a : ↥(heckeMainIndices D)) : G j a 1 ≠ 0 :=
    normalizedMainPairReciprocal_one_ne_zero (hp j a) (mainPairEmptyRow_hasEmptyRow (hp j a))
      (mainPairTestCoefficient_spec (hp j a) hq₂ y₀ hy₀).1
  let Fj (j : D.LiftIndex) := normalizedLiftVolumeReciprocal j (U j) (G j)
  obtain ⟨C, chainExponent, -, h_chain⟩ := D.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant
  let F := normalizedChainVolumeReciprocal chainExponent Fj
  have hF (ϑ : D.MFoldTwist) :
      F ϑ * D.targetLattice.volume ϑ = F 1 * D.targetLattice.volume 1 := by
    simp only [volume_targetLattice]
    exact normalizedChainVolumeReciprocal_mul_chainDeterminant (Fj := Fj)
      (by simpa only [chainNormQRatioFactor] using h_chain)
      (fun j ↦ normalizedLiftVolumeReciprocal_mul_normDet_sq j (hU j) (G j) (hG j)) ϑ
  have hF_ne : F 1 ≠ 0 := normalizedChainVolumeReciprocal_one_ne_zero chainExponent
    (fun j ↦ normalizedLiftVolumeReciprocal_one_ne_zero j (hU j) (G j) (hG j) (hG_ne j))
  have hF_arch (σ : ℂ ≃+* ℂ) : ‖σ (F 1)‖ ≤ exp (chainReciprocalArchExponent D) :=
    norm_map_normalizedChainVolumeReciprocal_one_le chainExponent (Fj := Fj) σ fun j ↦
      norm_map_normalizedLiftVolumeReciprocal_one_le j (hU j) (G := G j) σ fun a ↦
        norm_map_normalizedMainPairReciprocal_one_le (hp j a) (mainPairEmptyRow_hasEmptyRow (hp j a))
          (mainPairTestCoefficient_spec (hp j a) hq₂ y₀ hy₀).2.1 σ
  have h_ram (ι : PrimePadicIso) (j : D.LiftIndex) (p : D.CriticalPair) (u : ℤˣ)
      (h : p.IsRamified) :
      ‖ι.iso (p.ratio ((θ ι).powTwist j) u)⁻¹‖ ≤ exp (D.regularRatioLogBound ι.prime) :=
    hθ.norm_inv_ratio_le ι j p u h
  have hρ (ι : PrimePadicIso) : 0 ≤ D.regularRatioLogBound ι.prime := by
    unfold regularRatioLogBound
    exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast ι.prime.prop.one_le))
  have hF_loc (ι : PrimePadicIso) :
      ‖ι.iso (F (θ ι))‖ ≤ exp (chainReciprocalLocalExponent D ι.prime) := by
    refine norm_padic_normalizedChainVolumeReciprocal_le chainExponent (Fj := Fj) ι (θ ι) (hθ.coprime ι)
      (hρ ι) (a := liftReciprocalLocalExponent D ι.prime) (fun j ↦ ?_) (h_ram ι)
    exact norm_padic_normalizedLiftVolumeReciprocal_le j (hU j) (G := G j) ι ((θ ι).powTwist j) (hθ.coprime ι)
      (hθ.hasDenominatorsLe j ι).clearsProjection
      (fun a ↦ norm_padic_normalizedMainPairReciprocal_le (hp j a) (mainPairEmptyRow_hasEmptyRow (hp j a))
        hq₂ y₀ hy₀ ι ((θ ι).powTwist j) (hθ.coprime ι)
        ((hθ.hasDenominatorsLe j ι).mainPair _ (hp j a))
        (h_ram ι j q₂ 1 hq₂_ram))
      (fun b _ ↦ h_ram ι j (exchangePairAtPoint j b) (heckeRatioSign b) ((heckeValueRatioFactors_spec j).2.2.2.1 b))
  have hγ_loc (ι : PrimePadicIso) :
      ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ exp (auxiliaryScalarLocalExponent D ι.prime) := by
    have h := norm_padic_inv_rpow_mul_prod_le
      (s := range D.m ×ˢ range D.m) (R := fun ij ↦ D.turnRatio ij.1 ij.2)
      isRamifiedRatio_turnRatio_of_mem ι (θ ι) (hθ.coprime ι) (hρ ι) (h_ram ι) twistExponents
    have hγ_inv : ‖ι.iso (‖γ (θ ι)‖ : ℂ)⁻¹‖ ≤ exp (D.m * D.m * (D.t * D.regularRatioLogBound ι.prime)) := by
      simpa only [γ, hγ_norm, prod_product, card_product, card_range, Nat.cast_mul] using h
    rw [← inv_pow, map_pow, norm_pow, auxiliaryScalarLocalExponent]
    calc _ ≤ exp (D.m * D.m * (D.t * D.regularRatioLogBound ι.prime)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hγ_inv 2
      _ = _ := by rw [← exp_nat_mul]; norm_num
  -- Apply the product formula to a single number, estimated at every embedding.
  let Gram := (gram ℂ (D.targetLattice.lift 1 ∘ Sum.elim y z)).det
  let W := F 1 * Gram
  have hW : W ≠ 0 := mul_ne_zero hF_ne
    (det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ (injective_lift_targetLattice 1).injOn))
  have h_arch (σ : ℂ ≃+* ℂ) :
      ‖σ W‖ ≤ exp ((c + n' * D.auxiliaryFormLogNormSqBound) + chainReciprocalArchExponent D) := by
    dsimp only [W]
    rw [map_mul, norm_mul, exp_add, mul_comm ‖σ (F 1)‖]
    exact mul_le_mul_of_nonneg ((hc.sumElim hz_short).norm_map_det_gram_le σ) (hF_arch σ)
      (norm_nonneg _) (exp_nonneg _)
  let b (p : ℕ) : ℝ :=
    2 * e p + (n' * auxiliaryScalarLocalExponent D p + chainReciprocalLocalExponent D p) / log p
  have hb (p : ℕ) (hp : p.Prime) :
      b p * log p = 2 * (e p * log p) + n' * auxiliaryScalarLocalExponent D p +
        chainReciprocalLocalExponent D p := by
    have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
    dsimp only [b]
    rw [add_mul, div_mul_cancel₀ _ hlog.ne']
    ring
  have h_loc (ι : PrimePadicIso) : ‖ι.iso W‖ ≤ ((ι.prime : ℕ) : ℝ) ^ b ι.prime := by
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_comm (log _), hb _ ι.prime.prop]
    simpa only [W, Gram, mul_assoc] using
      D.targetLattice.norm_padic_mul_det_gram_one_le_of_volume_mul_eq h_card ι (θ ι) (hθ.coprime ι)
        (hF (θ ι)) (coords (θ ι) ι.prime) (coords (θ ι) ι.prime)
        (h_coords ι (θ ι) (hθ.coprime ι)) (h_coords ι.conj (θ ι) (hθ.coprime ι))
        (he ι (θ ι) (hθ.coprime ι)) (he ι.conj (θ ι) (hθ.coprime ι)) (hγ_ne _)
        (fun i ↦ hz_int i ι (θ ι) (hθ.coprime ι)) (fun i ↦ hz_int i ι.conj (θ ι) (hθ.coprime ι))
        (hF_loc ι) (hγ_loc ι)
  have h_nonneg : 0 ≤ c + 2 * δ + n' * (D.auxiliaryFormLogNormSqBound + D.auxiliaryScalarInverseNormSqLogBound) +
      D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound - D.mainAmount) := by
    refine nonneg_of_norm_le_of_sum_mul_log_le S hS hW h_arch h_loc fun T hT hST ↦ ?_
    rw [sum_congr rfl (fun p hp ↦ hb p (hT p hp))]
    simp only [sum_add_distrib, ← mul_sum]
    have h_index := mul_le_mul_of_nonneg_left (he_sum T hT hST) (show (0 : ℝ) ≤ 2 by positivity)
    have h_scalar := mul_le_mul_of_nonneg_left (sum_auxiliaryScalarLocalExponent_le (D := D) T hT)
      (show (0 : ℝ) ≤ n' by positivity)
    have h_chain_sum := chainReciprocalExponent_add_sum_le (D := D) T hT
    linarith
  have h_dim : (D.targetDim : ℝ) = n + n' := by exact_mod_cast h_card
  have h_missing : (D.targetDim : ℝ) - n = n' := by linarith
  rw [h_missing]
  linarith

end New.Data
