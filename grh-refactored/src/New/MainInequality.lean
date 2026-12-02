module

public import New.LowerBound.TheoremC
public import New.Spanning.EnoughForms
public import New.BesselPoincare.NearIsometry
public import New.UpperBound.TheoremASpanning
public import New.UpperBound.ProjectedPoincareIndex
public import New.UpperBound.GainExponentBounds
public import New.ThetaLift.TargetLattice
public import New.ThetaLift.Chain.RowChainLift
public import New.Lattice.TwistedLattice
public import New.ThetaLift.RowChain
public import New.NumberTheory.Size.PrimeSumRemainder

/-!
# The main inequality

One covolume, corrected by an index, is bounded from both sides. Write `dim` for the dimension of
the target (`targetDim`), `mainAmount` for the main amount and `rem` for the total remainder
(`totalRemainder`), weighted sums over primes less their expected values. Theorems A and B give a
family of `n ≤ dim` target forms, a bound `V` for the logarithm of the squared covolume of its lifts
(`TwistedLattice.CovolumeLe`) and bounds for its index at each finite place
(`TwistedLattice.SignedIndexAtLe`), whose prime-weighted sum is at most `δ` on finite
sets containing the gain primes. Up to errors,

    mainAmount ≤ (V + 2 δ) / dim ≤ mainAmount - (n / dim) m rem,

where the lower bound is Theorem C. The main amount cancels.

Notions from other files:

* `Data P`: the data for the parameters `P` (a modulus `q₀` and a prime `d`). They bundle
  scales `x`, `x₁`, `b` in prescribed ranges (`D.logB = log b`), the number `D.m` of lifts, a set
  of places of the CM field `D.E`, the `b`-places, which carry the weight `b`, and primes for the
  levels. `D.a = x b`, and `D.f` is the number of infinite places of `D.E`.
* `D.projectedPoincareAt D.besselPoint D.besselForm scale s`: the projected translate from the
  ramified source `D.RamifiedSourceForm` to the good target `D.TargetForm`, scaled by the
  inverse seesaw constant.
* `D.integralRamified`: the source forms that are integral at every `ι : PrimePadicIso`.
* `D.errorUnit`: the unit of loss `f a log³ b`.

## The inputs

* Theorem A: (a) `span_setOf_normSqAt_projectedPoincare_le_eq_top` (size) and
  (b) `signedIndexAtLe_projectedPoincare` (index).
* Target dimension: `targetDim_pos`.
* Theorem B: `exists_le_finrank_iSup_map_goodPoincare`.
* Theorem C: `integral_forms_long_of_signedIndexAtLe`, from a twist for each prime
  (`TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`) and the height of `Z(1) / Z(ξ_ι)`
  (`heightLe_chainDeterminant_one_div`).
* Hadamard's bound for the covolume: `TwistedLattice.covolumeLe_of_normSqAt_le`.
* The sign of the main amount: `mainAmount_nonneg`.

## What cancels, and where

* The main amount, between the upper and the lower bound: the comparison step of
  `star_inequality`.
* The gains `∑ gain_p log p` in the size of the chain, against the integral gains subtracted from
  the signed index. The difference is paid by the prime loss and rounding bounds.
* The constant `c₁ = (logDerivMean d 1 1).re`, between the period and the expected value
  `a (log (a / κ̄) + c₁)` of the prime sums:
  `jetSize_sub_mainPrimeSum_le`.
* The excesses `a log (κ̄ M rd_E / 2π)` of the `m` lifts, against `a log N`, up to `O(a log b)`.
  Here `κ̄` is the geometric mean of the weights `κ` over the `f` places and `rd_E` is the root
  discriminant of `E`:
  `mul_jetSize_sub_mainPrimeSum_sub_le`.
* The main terms `log x`, `log x₁` and `c₁` of the prime sums, against their expected value:
  `totalRemainder_eq`.
* A constant that depends on `q₀`, between the two cut-offs: `sum_aPlaces_primeSum`.

## The errors per dimension

| source   | where             | amount                              |
|----------|-------------------|-------------------------------------|
| size     | Theorem A (a)     | `f a log⁴ b`                        |
| index    | Theorems A (b), B | `20 log (1 + 2 b²) · f a log³ b`    |
| covolume | Theorem C         | `3 f a log⁴ b`                      |

The index enters twice, and the table shows the doubled amount. The family has `n ≥ dim / 2`
members, so `m rem` is at most twice the sum, and twice the sum is at most `f a log⁵ b`. The scales
are listed in `New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds`.

## Relation to the literature

Earlier bounds for sums over primes by size against divisibility: Pritsker, The Gelfond–Schnirelman
method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel zeros for L-functions of
characters with negative discriminant, 2000; Bombieri, Counting points on curves over finite fields,
Sém. Bourbaki 430, 1973; van Frankenhuijsen, The Riemann hypothesis for function fields over a
finite field, 2008.
-/

@[expose] public section

namespace New

open Real Finset Data Module Submodule

/-- **Main inequality.** For the data `D` we have `m rem ≤ f a log⁵ b`.

The parameters `P` are a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. The scales are
integers with `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`log log b ≥ 10¹² P.constantBound`. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  -- Choose many independent images of short integral forms, bound their covolume and index from
  -- above, and compare with the signed-index form of Theorem C.
  obtain ⟨scale, h_scale⟩ := seesaw_identity D.besselForm D.besselPoint
  let projected := D.projectedPoincareAt D.besselPoint D.besselForm scale
  have h_range (s : D.chosenGL) :
      (projected s).range = D.RamifiedSourceForm.map (D.goodPoincare s) :=
    D.range_projectedPoincareAt D.besselPoint D.besselForm scale s
  have h_dim_pos := D.targetDim_pos
  obtain ⟨t, ht_card, h_fill_raw⟩ := D.exists_le_finrank_iSup_map_goodPoincare
  have h_fill : (1 - 4 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ g ∈ t, (projected g).range) := by
    rw [iSup_congr fun g ↦ iSup_congr fun _ ↦ h_range g]
    exact h_fill_raw
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let gainPrimes : Finset ℕ := D.smallNonsplitPrimes ∪ {D.N}
  let gainSum : ℝ := ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p
  let roundedGainSum : ℝ := ∑ p ∈ gainPrimes, (D.gainExponent p : ℝ) * log p
  let B : ℝ := log D.shortSpanningThreshold
  let logClassFactor : ℝ := log D.projectedPoincareClassFactor
  let logNormSq : ℝ :=
    D.mainAmount - D.m * D.totalRemainder + 2 * gainSum + B + D.compositeLiftLogError +
      logClassFactor
  let indexPerDim : ℝ := 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit
  let short : Set D.RamifiedSourceForm :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (projected g φ)).normSqAt σ ≤ exp logNormSq}
  have hB : exp B = D.shortSpanningThreshold := exp_log D.shortSpanningThreshold_pos
  have h_span : span ℂ short = ⊤ :=
    D.span_setOf_normSqAt_projectedPoincare_le_eq_top h_scale B hB.ge
  -- The family: among the forms `projected g φ` with `g ∈ t` and `φ` short, a basis of
  -- their span.
  obtain ⟨n, y, h_indep, h_many, hy⟩ : ∃ (n : ℕ) (y : Fin n → D.TargetForm),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ projected g '' short := by
    let images : Set D.TargetForm := ⋃ g ∈ t, projected g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (projected g).range := by
      simp only [images, span_iUnion₂, span_image, h_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  -- Covolume: each form has squared length at most `exp logNormSq`.
  have h_cov : D.targetLattice.CovolumeLe y (n * logNormSq) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  -- Each translate contributes its local colength, and each vector contributes a gain.
  let e (p : ℕ) : ℝ :=
    #t * (finrank ℂ D.SourceForm * D.allowedLoss p) - n * (D.gainExponent p : ℝ)
  have he (ι : PrimePadicIso) : D.targetLattice.SignedIndexAtLe ι y (e ι.prime) := by
    refine (D.signedIndexAtLe_projectedPoincare h_scale ι t (fun i ↦ ?_)).mono ?_
    · obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
      exact ⟨g, hg, φ, D.integralRamified_subset_integralRamifiedAt ι hφ_int, hφ_eq⟩
    · dsimp only [e]
      apply sub_le_sub_right
      rw [mul_comm (finrank ℂ D.SourceForm : ℝ)]
      exact mul_le_mul_of_nonneg_left (D.localSourceColengthExponent_le_allowedLoss_mul_finrank ι)
        (by positivity)
  -- Sum the indices over primes. Every allowed set contains all the gain contributions.
  have he_sum (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) (h_sub : gainPrimes ⊆ U) :
      ∑ p ∈ U, e p * log p ≤ D.targetDim * indexPerDim - n * roundedGainSum := by
    have h_gain : ∑ p ∈ U, (D.gainExponent p : ℝ) * log p = roundedGainSum := by
      symm
      refine sum_subset h_sub fun p hp hp_missing ↦ ?_
      let : Fact p.Prime := ⟨hU p hp⟩
      rw [D.gainExponent_eq_zero_of_notMem p hp_missing, Int.cast_zero, zero_mul]
    have h_loss_sum : ∑ p ∈ U, #t * (finrank ℂ D.SourceForm * D.allowedLoss p) * log p ≤
        D.targetDim * indexPerDim := by
      have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
      have h_rank : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.RamifiedSourceForm := by
        exact_mod_cast D.finrank_sourceForm_le_two_mul
      calc
        _ = #t * ((finrank ℂ D.SourceForm : ℝ) * ∑ p ∈ U, D.allowedLoss p * log p) := by
          simp only [mul_assoc, mul_sum]
        _ ≤ #t * (2 * finrank ℂ D.RamifiedSourceForm * D.errorUnit) := by
          grw [D.sum_allowedLoss_mul_log_le U, h_rank]
        _ = #t * finrank ℂ D.RamifiedSourceForm * (2 * D.errorUnit) := by ring
        _ ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) * (2 * D.errorUnit) := by grw [ht_card]
        _ = D.targetDim * indexPerDim := by ring
    have h_gain_sum : ∑ p ∈ U, (n : ℝ) * ((D.gainExponent p : ℝ) * log p) =
        n * roundedGainSum := by rw [← mul_sum, h_gain]
    simp only [e, sub_mul, sum_sub_distrib, mul_assoc (n : ℝ), h_gain_sum]
    exact sub_le_sub_right h_loss_sum _
  have h_signed_raw := integral_forms_long_of_signedIndexAtLe h_indep gainPrimes
    (fun p hp ↦ D.prime_of_mem_smallNonsplitPrimes_union hp) he he_sum h_cov
  -- Round the contributions from the lower bound after assembling them in Theorem C.
  have h_signed :
      D.targetDim * (D.mainAmount - (loss + 2 * D.b)) ≤
        n * logNormSq + 2 * (D.targetDim * indexPerDim - n * roundedGainSum) := by
    have hb : 0 < D.b := HasLogBound.pos D
    have hx₁ : 0 ≤ D.x₁ := (HasLogBound.pos D).le
    have h_pair_norm : D.x ^ 33 + 8 * D.f ≤ D.denominatorBudget := D.le_of_hasLogBound
    have h_pair_test : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.denominatorBudget :=
      D.le_of_hasLogBound
    have h_pair_error : D.mainPairInverseRatioLogError ≤ 6 * D.denominatorBudget := by
      unfold mainPairInverseRatioLogError
      linarith [(D.le_of_hasLogBound : D.x₁ ≤ D.denominatorBudget)]
    have h_lift :
        D.liftDeterminantRatioLogError ≤ D.k * (D.logB * D.denominatorBudget) := by
      calc
        _ ≤ 3 * (D.f * D.m * D.b * D.logB ^ 2) + D.r * D.denominatorBudget +
            (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget)) := by
          unfold liftDeterminantRatioLogError
          gcongr
        _ ≤ _ := by simpa [add_assoc] using (D.le_of_hasLogBound :
          3 * (D.f * D.m * D.b * D.logB ^ 2) + D.r * D.denominatorBudget +
            10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget) ≤
            D.k * (D.logB * D.denominatorBudget))
    have h_lifts : D.m * D.liftDeterminantRatioLogError ≤ loss := by
      have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
      have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
      calc
        _ ≤ D.m * (D.k * (D.logB * D.denominatorBudget)) := by gcongr
        _ = loss := by
          dsimp only [loss]
          rw [denominatorBudget, errorUnit]
          field_simp
    have h_chain : D.chainDeterminantRatioScalarLogBound ≤ D.b := by
      have h_card : (D.m.choose 2 : ℝ) ≤ D.m * D.m := by
        exact_mod_cast (by simpa only [pow_two] using Nat.choose_le_pow D.m 2 :
          D.m.choose 2 ≤ D.m * D.m)
      exact (mul_le_mul_of_nonneg_right h_card (by positivity)).trans
        (D.le_of_hasLogBound : D.m * D.m * (D.t * D.x₁) ≤ D.b)
    have h_aux_norm : D.auxiliaryFormLogNormSqBound ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 := by
      unfold auxiliaryFormLogNormSqBound
      exact D.le_of_hasLogBound
    have h_aux_denom : D.auxiliaryScalarInverseNormSqHeightBound ≤ D.b := by
      unfold auxiliaryScalarInverseNormSqHeightBound
      exact D.le_of_hasLogBound
    have h_few : (D.targetDim : ℝ) - n ≤ 4 / D.b ^ 2 * D.targetDim := by linarith
    have h_cost : 4 * (2 * D.x₁ ^ 2 + D.b⁻¹) ≤ D.b := D.le_of_hasLogBound
    have h_completion :
        ((D.targetDim : ℝ) - n) *
          (D.auxiliaryFormLogNormSqBound + D.auxiliaryScalarInverseNormSqHeightBound) ≤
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
      D.compositeLiftLogError + B + logClassFactor + 2 * (gainSum - roundedGainSum) ≤ loss := by
    have h_lift := D.compositeLiftLogError_le_errorUnit
    have h_source : B ≤ D.errorUnit :=
      exp_le_exp.1 (hB.le.trans D.shortSpanningThreshold_le_exp_errorUnit)
    have h_class : logClassFactor ≤ D.x ^ 99 :=
      (log_le_iff_le_exp D.projectedPoincareClassFactor_pos).2 D.projectedPoincareClassFactor_le_exp
    have h_gain : gainSum - roundedGainSum ≤ D.errorUnit + D.b :=
      D.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le
    have h_overhead : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ loss := D.le_of_hasLogBound
    linarith
  have h_long : D.targetDim * (D.mainAmount - 3 * loss) ≤
      n * (D.mainAmount - D.m * D.totalRemainder + loss) + 2 * (D.targetDim * indexPerDim) := by
    have h_b_le_loss : D.b ≤ loss := D.le_of_hasLogBound
    calc
      _ ≤ D.targetDim * (D.mainAmount - (loss + 2 * D.b)) :=
        mul_le_mul_of_nonneg_left (by linarith) D.targetDim.cast_nonneg
      _ ≤ n * logNormSq + 2 * (D.targetDim * indexPerDim - n * roundedGainSum) := h_signed
      _ ≤ _ := by
        dsimp only [logNormSq]
        linarith [mul_le_mul_of_nonneg_left h_round (Nat.cast_nonneg n)]
  have h_loss_pos : 0 < loss := HasLogBound.pos D
  have h_main : n * (D.mainAmount + loss) ≤ D.targetDim * (D.mainAmount + loss) :=
    mul_le_mul_of_nonneg_right hn_le (add_nonneg D.mainAmount_nonneg h_loss_pos.le)
  let err : ℝ := 4 * loss + 2 * indexPerDim
  have h_both : n * (D.m * D.totalRemainder) ≤ D.targetDim * err := by
    simp only [err]
    linarith [h_long, h_main]
  -- Divide by `n ≥ targetDim / 2 > 0`.
  have h_half : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by grw [h_many]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 h_dim_pos).trans_le h_half) zero_le_two
  -- The errors are of smaller order than `f a log⁵ b`.
  have h_err : |2 * err| ≤ D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc n * (D.m * D.totalRemainder) ≤ D.targetDim * |err| := by grw [h_both, ← le_abs_self]
    _ ≤ n * 2 * |err| := by grw [h_half]
    _ = n * |2 * err| := by rw [abs_mul, Nat.abs_ofNat, mul_assoc]
    _ ≤ n * (D.f * D.a * D.logB ^ 5) := by grw [h_err]

end New
