module

public import New.AutomorphicForm.SourceForms.RamificationDimensions
public import New.MainInequality.Application.VolumeProductFormula
public import New.MainInequality.Application.PoincareSpanningInputs
public import New.MainInequality.Application.SecondMoment
public import Foundations.LinearAlgebra.TheoremB
public import New.BesselPoincare.NearIsometry
public import New.AutomorphicForm.FormSpaces.GoodLevelDimension
public import New.UpperBound.TheoremASpanning
public import New.UpperBound.ProjectedPoincareLocalBounds
public import New.UpperBound.GainExponentBounds
public import New.ThetaLift.LowerRow.TargetLattice
public import New.ThetaLift.LowerRow.RowChainLift
public import NumberTheory.ProductFormula.ProductFormula
public import New.ThetaLift.LowerRow.RowChain
public import New.NumberTheory.PrimeSums.PrimeSumRemainder

/-!
# The main inequality

One covolume, corrected by an index, is bounded from both sides. Write `dim` for the dimension of
the target (`targetDim`), `mainAmount` for the main amount and `rem` for the total remainder
(`totalRemainder`), weighted sums over primes less their expected values. Theorems A and B give a
family of `n ≤ dim` target forms, a bound `V` for the logarithm of the squared covolume of its lifts
(`TwistedLattice.CovolumeLe`) and bounds `p ^ e p` for the full-family minor norms
(`targetIndexNorm`) at the allowed twists. The sum of `e p * log p` is at most `δ` on finite
sets containing the gain primes. Up to errors,

    mainAmount ≤ (V + 2 δ) / dim ≤ mainAmount - (n / dim) m rem,

where the lower bound is Theorem C. The main amount cancels.

Notions from other files:

* `Data P`: the data for the parameters `P` (a modulus `q₀` and a prime `d`). They bundle
  scales `x`, `x₁`, `b` in prescribed ranges (`D.logB = log b`), the number `D.m` of lifts, a set
  of places of the CM field `D.E`, the `b`-places, which carry the weight `b`, and primes for the
  levels. `D.a = x b`, and `D.f` is the number of infinite places of `D.E`.
* `D.projectedPoincareAt period.1 period.2 scale s`: the projected translate from the
  ramified source `D.RamifiedSourceForm` to the good target `D.TargetForm`, scaled by the
  inverse seesaw constant.
* `D.integralRamified`: the source forms that are integral at every `ι : PrimePadicIso`.
* `D.errorUnit`: the unit of loss `f a log³ b`.

## The inputs

* Theorem A: (a) `span_setOf_normSqAt_projectedPoincare_le_eq_top` (size) and
  (b) `exists_targetMinorCoordinates_projectedPoincare` (minor norms and source colength).
* Target dimension: `targetDim_pos`.
* Theorem B: `exists_few_translates_finrank_map_ge` applied to the scaled Poincaré map.
* Theorem C gives the normalized chain volume reciprocal and the auxiliary forms.
  `mul_totalRemainder_le_of_short_target_family` specializes the short-family
  bound for twisted lattices to the target forms.

## What cancels, and where

* The main amount, between the upper and the lower bound:
  `TwistedLattice.mul_remainder_le_of_short_family`.
* The gains `∑ gain_p log p` in the size of the chain, against the integral gains subtracted from
  the signed index. The difference is paid by the prime loss and rounding bounds.
* The constant `c₁ = (logDerivMean d 1 1).re`, between the period and the expected value
  `a (log (a / κ̄) + c₁)` of the prime sums:
  `New.jetSize_sub_logMean_le`.
* The excesses `a log (κ̄ M rd_E / 2π)` of the `m` lifts, against `a log N`, up to `O(a log b)`.
  Here `κ̄` is the geometric mean of the weights `κ` over the `f` places and `rd_E` is the root
  discriminant of `E`:
  `New.mul_jetSize_sub_logMean_sub_logLevel_le`.
* The main terms `log x`, `log x₁` and `c₁` of the prime sums, against their expected value:
  `New.sum_classOne_weightedPrimeSum_sub_logMean_eq`.
* A constant that depends on `q₀`, between the two cut-offs: `sum_aPlaces_primeSum`.

## The errors per dimension

| source   | where             | amount                              |
|----------|-------------------|-------------------------------------|
| size     | Theorem A (a)     | `f a log⁴ b`                        |
| index    | Theorems A (b), B | `20 log (1 + 2 b²) · f a log³ b`    |
| covolume | Theorem C         | `3 f a log⁴ b`                      |

The index enters twice, and the table shows the doubled amount. The family has `n ≥ dim / 2`
members, so `m rem` is at most twice the sum, and twice the sum is at most `f a log⁵ b`. The scales
are listed in `New.NumberTheory.Sizes.ArithmeticScaleBounds`.

## Relation to the literature

Earlier bounds for sums over primes by size against divisibility: Pritsker, The Gelfond–Schnirelman
method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel zeros for L-functions of
characters with negative discriminant, 2000; Bombieri, Counting points on curves over finite fields,
Sém. Bourbaki 430, 1973; van Frankenhuijsen, The Riemann hypothesis for function fields over a
finite field, 2008.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

open ProductFormula

namespace New

open Real Finset Data Module Submodule

/-- **Main inequality.** For the data `D` we have `m rem ≤ f a log⁵ b`.

The parameters `P` are a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. The scales are
integers with `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`log log b ≥ 10¹² P.constantBound`. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  -- Choose many independent images of short integral forms and use their index bound
  -- in the product formula for the target lattice.
  let period := D.filling_fits.besselPeriodInputs (fun v ↦ (D.besselSystemWithAverage v).2)
  obtain ⟨scale, h_scale⟩ := seesaw_identity (D := D) period.2 period.1
  let projected := D.projectedPoincareAt period.1 period.2 scale
  have h_dim_pos := D.targetDim_pos
  let spanError := D.poincareSpanningError
  let translateFactor : ℝ := 5 / 2 * (1 + log (16 * spanError)⁻¹)
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  let sourceCoords : D.SourceForm ≃ₗ[ℂ] _ := D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)
  let ramifiedCoords := D.RamifiedSourceForm.map sourceCoords.toLinearMap
  let ρ : Representation ℂ D.chosenGL (D.PrincipalForm (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  let pr₀ := ρ.asAlgebraHom D.e₀
  let scaledPoincare : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.scaledPoincare
  have h_unitary (s : D.chosenGL) (x y : D.PrincipalForm (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute pr₀ (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  have h_near : IsNearIsometry (pr₀ ∘ₗ scaledPoincare) D.poincareSpanningError :=
    D.isNearIsometry_e₀_comp_scaledPoincare.mono (le_max_left ..)
  have h_factor : BesselSeriesData.secondMomentFactor D.b ≤ 1 + D.poincareSpanningError := by
    have h : BesselSeriesData.secondMomentFactor D.b - 1 ≤ D.poincareSpanningError := le_max_right ..
    linarith
  have h_moment : finrank ℂ pr₀.range *
      ∑ s : D.chosenGL,
        hilbertSchmidtNorm (scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ scaledPoincare) ^ 2 ≤
      Fintype.card D.chosenGL * ((1 + D.poincareSpanningError) *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ^ 2) := by
    grw [BesselSeriesData.finrank_source_eq_sourceDim, ← h_factor]
    exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le
  obtain ⟨translateSet, h_count, h_fill_raw⟩ := exists_few_translates_finrank_map_ge h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm h_dim_pos ramifiedCoords
    D.poincareSpanningError_pos D.poincareSpanningError_lt_one_div_sixteen h_near h_moment
  have ht_card : #translateSet * finrank ℂ D.SourceForm ≤ translateFactor * D.targetDim := by
    simpa only [← sourceCoords.finrank_eq] using h_count
  have h_image :
      (⨆ s ∈ translateSet, ramifiedCoords.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ scaledPoincare)) =
        ⨆ s ∈ translateSet, (projected s).range :=
    iSup_congr fun s ↦ iSup_congr fun _ ↦ D.map_scaledPoincare_eq_range_projectedPoincareAt scale s
  have h_dim : finrank ℂ ramifiedCoords = finrank ℂ D.RamifiedSourceForm :=
    sourceCoords.finrank_map_eq _
  have hε_pos : 0 < spanError := D.poincareSpanningError_pos
  have hb : 1000 ≤ D.b := D.filling.thousand_le_b
  have hb₁ : 1 ≤ D.b := D.filling.one_le_b
  have h_u_nonneg : 0 ≤ (D.b ^ 4)⁻¹ := by positivity
  have h_six_nonneg : 0 ≤ (D.b ^ 6)⁻¹ := by positivity
  have h_log_inv : log (16 * spanError)⁻¹ ≤ 4 * D.logB := by
    have h_err_ge : (D.b ^ 4)⁻¹ ≤ 16 * spanError := by
      have h_near_le : BesselSeriesData.nearIsometryError D.b ≤ spanError := le_max_left ..
      unfold BesselSeriesData.nearIsometryError at h_near_le
      linarith
    have h_inv : (16 * spanError)⁻¹ ≤ D.b ^ 4 := by
      calc _ ≤ ((D.b ^ 4)⁻¹)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2 h_err_ge
        _ = _ := inv_inv _
    simpa only [log_pow, Nat.cast_ofNat, Data.b, log_exp] using
      log_le_log (by positivity) h_inv
  have h_log_nonneg : 0 ≤ log (16 * spanError)⁻¹ := by
    apply log_nonneg
    refine (one_le_inv₀ (by positivity)).2 ?_
    linarith [D.poincareSpanningError_lt_one_div_sixteen]
  have h_factor_nonneg : 0 ≤ translateFactor := by
    dsimp only [translateFactor]
    positivity
  have h_factor_le : translateFactor ≤ 5 * log (1 + 2 * D.b ^ 2) := by
    have h_ln2 : 1 ≤ 2 * log (2 : ℝ) := by
      calc 1 ≤ log (4 : ℝ) := (le_log_iff_exp_le (by norm_num)).2 (by linarith [exp_one_lt_three])
        _ = 2 * log (2 : ℝ) := by
          have h_four : (2 : ℝ) ^ 2 = 4 := by norm_num
          simpa only [h_four, Nat.cast_ofNat] using (log_pow (2 : ℝ) 2)
    have h_log_base : log (2 * D.b ^ 2) ≤ log (1 + 2 * D.b ^ 2) :=
      log_le_log (by positivity) (by linarith)
    rw [log_mul (by norm_num) (by positivity), log_pow] at h_log_base
    norm_num at h_log_base
    dsimp only [translateFactor]
    linarith only [h_ln2, h_log_inv, h_log_base]
  have hε_small : spanError ≤ (8 * D.b ^ 2)⁻¹ := by
    let u := (D.b ^ 4)⁻¹
    have hu : u ≤ 1 / 10 := by
      dsimp only [u]
      grw [← hb]
      norm_num
    have h_inv : (D.b ^ 6)⁻¹ ≤ u := by
      dsimp only [u]
      gcongr
      norm_num
    have h_near : BesselSeriesData.nearIsometryError D.b ≤ 6 * u := by
      unfold BesselSeriesData.nearIsometryError
      linarith
    have h_moment : BesselSeriesData.secondMomentFactor D.b - 1 ≤ 6 * u := by
      have h_gain : 0 ≤ u * (1 - 6 * u) := mul_nonneg h_u_nonneg (by linarith)
      have h_ratio : (1 + 4 * u) / (1 - u) ≤ 1 + 6 * u :=
        (div_le_iff₀ (by linarith)).2 (by linarith)
      simpa only [BesselSeriesData.secondMomentFactor, u, div_eq_mul_inv, add_sub_cancel_left] using
        (sub_le_sub_right h_ratio 1)
    have h_compare : 6 / D.b ^ 4 ≤ (8 * D.b ^ 2)⁻¹ := calc
      _ ≤ 9 / D.b ^ 4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := D.le_of_hasLogBound
    exact (max_le h_near h_moment).trans (by simpa [u, div_eq_mul_inv] using h_compare)
  let missingDim : ℝ := 16 * spanError * D.targetDim +
    #translateSet * (finrank ℂ D.SourceForm - finrank ℂ D.RamifiedSourceForm : ℝ)
  have h_missing : missingDim ≤ 4 / D.b ^ 2 * D.targetDim := by
    have h_codim : (finrank ℂ D.SourceForm - finrank ℂ D.RamifiedSourceForm : ℝ) ≤
        D.f / (D.N - 1) * finrank ℂ D.SourceForm := by
      linarith [D.le_finrank_ramifiedSourceForm]
    have h_count : #translateSet * finrank ℂ D.SourceForm ≤ 5 * log (1 + 2 * D.b ^ 2) * D.targetDim :=
      ht_card.trans (mul_le_mul_of_nonneg_right h_factor_le D.targetDim.cast_nonneg)
    have h_small : (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) ≤ 2 / D.b ^ 2 :=
      D.le_of_hasLogBound
    have h_codim_loss : #translateSet * (finrank ℂ D.SourceForm - finrank ℂ D.RamifiedSourceForm : ℝ) ≤
        2 / D.b ^ 2 * D.targetDim :=
      calc #translateSet * (finrank ℂ D.SourceForm - finrank ℂ D.RamifiedSourceForm : ℝ)
          ≤ #translateSet * ((D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm) := by grw [h_codim, D.f_div_N_sub_one_le]
        _ = (D.b ^ 8)⁻¹ * (#translateSet * finrank ℂ D.SourceForm) := by ring
        _ ≤ (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2) * D.targetDim) := by grw [h_count]
        _ = (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) * D.targetDim := by ring
        _ ≤ _ := by grw [h_small]
    have h_near_loss : 16 * spanError * D.targetDim ≤ 2 / D.b ^ 2 * D.targetDim := by
      apply mul_le_mul_of_nonneg_right _ D.targetDim.cast_nonneg
      calc _ ≤ 16 * (8 * D.b ^ 2)⁻¹ := by gcongr
        _ = _ := by ring
    calc missingDim ≤ 2 / D.b ^ 2 * D.targetDim + 2 / D.b ^ 2 * D.targetDim :=
          add_le_add h_near_loss h_codim_loss
      _ = _ := by ring
  have h_fill : (D.targetDim : ℝ) - missingDim ≤
      finrank ℂ ↥(⨆ g ∈ translateSet, (projected g).range) := by
    have h_target_rank : finrank ℂ pr₀.range = D.targetDim := rfl
    rw [h_image, h_dim, ← sourceCoords.finrank_eq, h_target_rank] at h_fill_raw
    dsimp only [missingDim, spanError]
    linarith [h_fill_raw]
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let gainPrimes : Finset ℕ := D.smallNonsplitPrimes ∪ {D.N}
  let gainSum : ℝ := ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p
  let roundedGainSum : ℝ := ∑ p ∈ gainPrimes, (D.gainExponent p : ℝ) * log p
  let B : ℝ := log D.shortSpanningThreshold
  let logClassFactor : ℝ := log D.projectedPoincareClassFactor
  let shortLengthError : ℝ := B + D.compositeLiftLogError + logClassFactor
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + 2 * gainSum + shortLengthError
  let indexPerDim : ℝ := translateFactor * D.errorUnit
  let short : Set D.RamifiedSourceForm :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (projected g φ)).normSqAt σ ≤ exp logNormSq}
  have hB : exp B = D.shortSpanningThreshold := exp_log D.shortSpanningThreshold_pos
  have h_span : span ℂ short = ⊤ := by
    simpa only [short, logNormSq, shortLengthError, gainSum, logClassFactor, add_assoc] using
      D.span_setOf_normSqAt_projectedPoincare_le_eq_top h_scale B hB.ge
  -- The family: among the forms `projected g φ` with `g ∈ translateSet` and `φ` short, a basis of
  -- their span.
  obtain ⟨n, y, h_indep, h_many, hy⟩ : ∃ (n : ℕ) (y : Fin n → D.TargetForm),
      LinearIndependent ℂ y ∧ (D.targetDim : ℝ) - missingDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ translateSet, y i ∈ projected g '' short := by
    let images : Set D.TargetForm := ⋃ g ∈ translateSet, projected g '' short
    have span_eq : span ℂ images = ⨆ g ∈ translateSet, (projected g).range := by
      simp only [images, span_iUnion₂, span_image, h_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  have hy_short (i : Fin n) (σ : ℂ ≃+* ℂ) : D.targetLattice.normSqAt (y i) σ ≤ exp logNormSq := by
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  -- Each translate contributes its source colength, and each vector contributes a gain.
  obtain ⟨κ, coords, h_colength, h_minors⟩ :=
    D.exists_targetMinorCoordinates_projectedPoincare h_scale translateSet (y := y)
      (fun ι i ↦ by
        obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
        exact ⟨g, hg, φ, D.integralRamified_subset_integralRamifiedAt ι hφ_int, hφ_eq⟩)
  let e (p : ℕ) : ℝ :=
    #translateSet * (finrank ℂ D.SourceForm * D.allowedLoss p) - n * (D.gainExponent p : ℝ)
  have he (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (hϑ : Nat.Coprime ι.prime ϑ.normQ) :
      (D.targetIndexNorm ι ϑ (coords ϑ ι.prime) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime := by
    refine (h_minors ι ϑ hϑ).2.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ι.prime.prop.one_le) ?_)
    dsimp only [e]
    apply sub_le_sub_right
    rw [mul_comm (finrank ℂ D.SourceForm : ℝ)]
    exact mul_le_mul_of_nonneg_left (h_colength ι.prime) (by positivity)
  -- Sum the indices over primes. Every allowed set contains all the gain contributions.
  have he_sum (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) (h_sub : gainPrimes ⊆ U) :
      ∑ p ∈ U, e p * log p ≤ D.targetDim * indexPerDim - n * roundedGainSum := by
    have h_gain : ∑ p ∈ U, (D.gainExponent p : ℝ) * log p = roundedGainSum := by
      symm
      refine sum_subset h_sub fun p hp hp_missing ↦ ?_
      let : Fact p.Prime := ⟨hU p hp⟩
      rw [D.gainExponent_eq_zero_of_notMem p hp_missing, Int.cast_zero, zero_mul]
    have h_loss_sum : ∑ p ∈ U, #translateSet * (finrank ℂ D.SourceForm * D.allowedLoss p) * log p ≤
        D.targetDim * indexPerDim := by
      have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
      calc
        _ = #translateSet * ((finrank ℂ D.SourceForm : ℝ) * ∑ p ∈ U, D.allowedLoss p * log p) := by
          simp only [mul_assoc, mul_sum]
        _ ≤ #translateSet * ((finrank ℂ D.SourceForm : ℝ) * D.errorUnit) := by
          grw [D.sum_allowedLoss_mul_log_le U]
        _ = (#translateSet * finrank ℂ D.SourceForm) * D.errorUnit := by ring
        _ ≤ (translateFactor * D.targetDim) * D.errorUnit :=
          mul_le_mul_of_nonneg_right ht_card h_errorUnit_nonneg
        _ = _ := by dsimp only [indexPerDim]; ring
    have h_gain_sum : ∑ p ∈ U, (n : ℝ) * ((D.gainExponent p : ℝ) * log p) =
        n * roundedGainSum := by rw [← mul_sum, h_gain]
    simp only [e, sub_mul, sum_sub_distrib, mul_assoc (n : ℝ), h_gain_sum]
    exact sub_le_sub_right h_loss_sum _
  have h_remainder := mul_totalRemainder_le_of_short_target_family
    (G := gainSum) (Ghat := roundedGainSum) (ε := shortLengthError) (δ := D.targetDim * indexPerDim)
    D.finrank_targetForm_ne_zero h_indep hy_short gainPrimes
    (fun p hp ↦ Nat.prime_of_mem_filter_prime_union_singleton D.N_prime hp) coords
    (fun ι ϑ hϑ ↦ (h_minors ι ϑ hϑ).1) he
    (fun U hU h_sub ↦ by linarith only [he_sum U hU h_sub])
  -- Bound the costs of the normalized volume and completing the family.
  have h_volume_completion :
      D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound) +
        ((D.targetDim : ℝ) - n) * (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b + ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁) ≤
      D.targetDim * (loss + 2 * D.b) := by
    have hb : 0 < D.b := HasLogBound.pos D
    have hx₁ : 0 ≤ D.x₁ := (HasLogBound.pos D).le
    have h_pair_norm : D.x ^ 33 + 8 * D.f ≤ D.projectionDenominatorLogBudget := D.le_of_hasLogBound
    have h_pair_test : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.projectionDenominatorLogBudget :=
      D.le_of_hasLogBound
    have h_pair_error : D.mainPairInverseRatioLogError ≤ 6 * D.projectionDenominatorLogBudget := by
      unfold mainPairInverseRatioLogError
      linarith [(D.le_of_hasLogBound : D.x₁ ≤ D.projectionDenominatorLogBudget)]
    have h_lift :
        D.liftDeterminantRatioLogError ≤ D.k * (D.logB * D.projectionDenominatorLogBudget) := by
      calc
        _ ≤ 3 * (D.f * D.m * D.b * D.logB ^ 2) + D.r * D.projectionDenominatorLogBudget +
            (10 * D.m * D.x₁ + D.k * (6 * D.projectionDenominatorLogBudget)) := by
          unfold liftDeterminantRatioLogError
          gcongr
        _ ≤ _ := by simpa [add_assoc] using (D.le_of_hasLogBound :
          3 * (D.f * D.m * D.b * D.logB ^ 2) + D.r * D.projectionDenominatorLogBudget +
            10 * D.m * D.x₁ + D.k * (6 * D.projectionDenominatorLogBudget) ≤
            D.k * (D.logB * D.projectionDenominatorLogBudget))
    have h_lifts : D.m * D.liftDeterminantRatioLogError ≤ loss := by
      have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
      have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
      calc
        _ ≤ D.m * (D.k * (D.logB * D.projectionDenominatorLogBudget)) := by gcongr
        _ = loss := by
          dsimp only [loss]
          rw [projectionDenominatorLogBudget, errorUnit]
          field_simp
    have h_chain : D.chainDeterminantRatioScalarLogBound ≤ D.b := by
      have h_card : (D.m.choose 2 : ℝ) ≤ D.m * D.m := by
        exact_mod_cast (by simpa only [pow_two] using Nat.choose_le_pow D.m 2 :
          D.m.choose 2 ≤ D.m * D.m)
      exact (mul_le_mul_of_nonneg_right h_card (by positivity)).trans
        (D.le_of_hasLogBound : D.m * D.m * (D.t * D.x₁) ≤ D.b)
    have h_aux_norm : ThetaLift.auxiliaryFormLogNormSqBound D.x D.b ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 := by
      unfold ThetaLift.auxiliaryFormLogNormSqBound
      exact D.le_of_hasLogBound
    have h_aux_denom : ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁ ≤ D.b := by
      unfold ThetaLift.auxiliaryScalarInverseNormSqLogBound
      exact D.le_of_hasLogBound
    have h_few : (D.targetDim : ℝ) - n ≤ 4 / D.b ^ 2 * D.targetDim := by
      linarith [h_many, h_missing]
    have h_cost : 4 * (2 * D.x₁ ^ 2 + D.b⁻¹) ≤ D.b := D.le_of_hasLogBound
    have h_completion :
        ((D.targetDim : ℝ) - n) *
          (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b + ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁) ≤
        D.targetDim * D.b := by
      calc
        _ ≤ ((D.targetDim : ℝ) - n) * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) :=
          mul_le_mul_of_nonneg_left (add_le_add h_aux_norm h_aux_denom) (sub_nonneg.2 hn_le)
        _ ≤ 4 / D.b ^ 2 * D.targetDim * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by gcongr
        _ = D.targetDim * (4 * (2 * D.x₁ ^ 2 + D.b⁻¹)) := by field
        _ ≤ D.targetDim * D.b := by gcongr
    have h_det := mul_le_mul_of_nonneg_left (add_le_add h_lifts h_chain) D.targetDim.cast_nonneg
    linarith
  -- The gain in the size and the integral gain in the index cancel up to the rounding loss.
  have h_round :
      shortLengthError + 2 * (gainSum - roundedGainSum) ≤ loss := by
    dsimp only [shortLengthError]
    have h_lift := D.compositeLiftLogError_le_errorUnit
    have h_source : B ≤ D.errorUnit :=
      exp_le_exp.1 (hB.le.trans D.shortSpanningThreshold_le_exp_errorUnit)
    have h_class : logClassFactor ≤ D.x ^ 99 :=
      (log_le_iff_le_exp D.projectedPoincareClassFactor_pos).2 D.projectedPoincareClassFactor_le_exp
    have h_gain : gainSum - roundedGainSum ≤ D.errorUnit + D.b :=
      D.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le
    have h_overhead : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ loss := D.le_of_hasLogBound
    linarith
  have h_loss_pos : 0 < loss := HasLogBound.pos D
  let err : ℝ := 4 * loss + 2 * indexPerDim
  have h_both : n * (D.m * D.totalRemainder) ≤ D.targetDim * err := by
    have h_b_le_loss : D.b ≤ loss := D.le_of_hasLogBound
    have h_short_loss := (mul_le_mul_of_nonneg_left h_round (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_right hn_le h_loss_pos.le)
    have h_volume_loss : D.targetDim * (loss + 2 * D.b) ≤ D.targetDim * (3 * loss) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_b_le_loss]) D.targetDim.cast_nonneg
    dsimp only [err]
    linarith only [h_remainder, h_volume_completion, h_short_loss, h_volume_loss]
  -- Divide by `n ≥ targetDim / 2 > 0`.
  have h_half : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by
        have h_many_rounded : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n := by
          calc _ = (D.targetDim : ℝ) - (4 / D.b ^ 2) * D.targetDim := by ring
            _ ≤ _ := by linarith [h_many, h_missing]
        grw [h_many_rounded]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 h_dim_pos).trans_le h_half) zero_le_two
  -- The errors are of smaller order than `f a log⁵ b`.
  have h_idx_nonneg : 0 ≤ indexPerDim := mul_nonneg h_factor_nonneg (HasLogBound.pos D).le
  have h_idx_le : indexPerDim ≤ 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit := by
    apply mul_le_mul_of_nonneg_right _ (HasLogBound.pos D).le
    have h_log_budget : 0 ≤ log (1 + 2 * D.b ^ 2) :=
      log_nonneg (by nlinarith [sq_nonneg D.b])
    linarith only [h_factor_le, h_log_budget]
  have h_err : |2 * err| ≤ D.f * D.a * D.logB ^ 5 := by
    have h_nonneg : 0 ≤ 2 * err := by
      dsimp only [err]
      linarith only [h_loss_pos, h_idx_nonneg]
    rw [abs_of_nonneg h_nonneg]
    calc
      2 * err ≤ 2 * (4 * loss + 2 * (10 * log (1 + 2 * D.b ^ 2) * D.errorUnit)) := by
        dsimp only [err]
        grw [h_idx_le]
      _ ≤ _ := D.le_of_hasLogBound
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc n * (D.m * D.totalRemainder) ≤ D.targetDim * |err| := by grw [h_both, ← le_abs_self]
    _ ≤ n * 2 * |err| := by grw [h_half]
    _ = n * |2 * err| := by rw [abs_mul, Nat.abs_ofNat, mul_assoc]
    _ ≤ n * (D.f * D.a * D.logB ^ 5) := by grw [h_err]

end New
