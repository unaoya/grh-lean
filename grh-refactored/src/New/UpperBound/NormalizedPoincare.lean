module

public import New.UpperBound.TheoremASpanning
public import New.AutomorphicForm.RamifiedSourceForms.RamificationProjection
public import New.AutomorphicForm.RamifiedSourceForms.Integrality
public import New.NumberTheory.Size.PrimeLossBounds

/-!
# The normalized Poincaré map

At each prime `p`, the projected lift is divisible by `p ^ g_p` on the appropriate integral
source module, with `g_p = gainExponent p`. The positive rational number
`c_B = ∏ p ^ (-g_p)` combines those local factors. A positive rational number is determined by
its absolute values at all finite primes, so multiplication by `c_B` has the same effect on
integrality at `p` as multiplication by `p ^ (-g_p)`. On the archimedean side multiplication by
`c_B` scales the squared norm by `c_B ^ 2`. The finite-place bounds for the normalized map are
in `New.UpperBound.TheoremAIndex`.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-- The positive rational number `c_B = ∏ p ^ (-g_p)`, the product taken over the non-split primes
below `x₁` and the level `N`. -/
def invGainFactor : ℚ := ∏ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (p : ℚ) ^ (-D.gainExponent p)

lemma invGainFactor_pos : 0 < D.invGainFactor :=
  prod_pos fun _ hp ↦ zpow_pos (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hp).pos) _

/-- The summed gains before rounding exceed the summed integral gains by at most
`errorUnit + b`, including any loss at the level prime. -/
lemma sum_gain_mul_log_sub_sum_gainExponent_mul_log_le :
    (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) -
      (∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gainExponent p : ℝ) * log p) ≤
    D.errorUnit + D.b := by
  -- The level `N` is at least `x₁`, so it has no gain.
  have h_gain : ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, D.gain p * log p := by
    refine sum_subset subset_union_left fun p hp hp_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hp).resolve_left hp_notMem),
      D.gain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  rw [h_gain, ← sum_sub_distrib]
  calc
    _ = ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gain p - D.gainExponent p) * log p := by
      simp only [sub_mul]
    _ ≤ ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.allowedLoss p + 1) * log p := by
      refine sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_ ?_
      · unfold gainExponent
        linarith [Int.sub_one_lt_floor (D.gain p - D.allowedLoss p)]
      · exact log_nonneg (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hp).one_le)
    _ ≤ D.errorUnit + D.b := by
      simp only [add_mul, one_mul, sum_add_distrib]
      exact add_le_add (D.sum_allowedLoss_mul_log_le _) D.sum_log_smallNonsplitPrimes_union_le

/-- The number `c_B = D.invGainFactor` satisfies `log c_B ≤ -∑ gain_p log p + f a log³ b + b`, the
sum taken over the non-split primes `p` below the cut-off `x₁ = D.x₁`. -/
lemma log_invGainFactor_le :
    log D.invGainFactor ≤ -∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit + D.b := by
  have h_ne : ∀ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (p : ℝ) ^ (-D.gainExponent p) ≠ 0 := fun p hp ↦
    zpow_ne_zero _ (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hp).ne_zero)
  have h_log : log D.invGainFactor =
      ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, -D.gainExponent p * log p := by
    push_cast [invGainFactor, log_prod h_ne, log_zpow]
    rfl
  rw [h_log]
  simp only [neg_mul, sum_neg_distrib]
  linarith [D.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le]

/-- The integral gain exponent vanishes outside its finite set of primes. -/
lemma gainExponent_eq_zero_of_notMem (p : ℕ) [Fact p.Prime]
    (hp : p ∉ D.smallNonsplitPrimes ∪ {D.N}) : D.gainExponent p = 0 := by
  obtain ⟨h_notMem, hN⟩ := (notMem_union.mp hp)
  have h_cases : chiK P.d p = 1 ∨ D.x₁ ≤ p :=
    chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
  simp [gainExponent, D.gain_eq_zero h_cases, D.divisibilityError_eq_zero (by simpa using hN) h_cases]

/-- For a prime `p`, the absolute value in `ℂ_p` of `c_B = D.invGainFactor` is that of
`p ^ (-g_p)`. -/
lemma norm_invGainFactor (p : ℕ) [hp : Fact p.Prime] :
    ‖(D.invGainFactor : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ (-D.gainExponent p) := by
  push_cast [invGainFactor]
  rw [norm_prod, prod_eq_single p, norm_zpow]
  · intro q hq hqp
    have h_coprime : p.Coprime q :=
      (Nat.coprime_primes hp.out (D.prime_of_mem_smallNonsplitPrimes_union hq)).2 hqp.symm
    rw [norm_zpow, h_coprime.norm_natCast_eq_one, one_zpow]
  · intro hp
    simp [D.gainExponent_eq_zero_of_notMem p hp]

/-- The map `φ ↦ c_B y`, with `y = #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. It is the translate `s 𝔭` of
`𝔭 = c_B c_ss⁻¹ #Ḡ · e₀ 𝒫`. -/
def normalizedPoincare (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.TargetForm :=
  (D.invGainFactor : ℂ) • D.projectedPoincare s

/-- The map `D.normalizedPoincare s` is `c_B = D.invGainFactor` times `D.projectedPoincare s`, the
map `#Ḡ · e₀ s c_ss⁻¹ 𝒫` from ramified source forms to target forms. The positive rational factor
`c_B` multiplies the squared norm `‖Θ₁ ·‖_σ²` by `exp (2 log c_B)`, for every automorphism `σ` of
`ℂ`. -/
lemma normSqAt_normalizedPoincare (s : D.chosenGL) (φ : D.RamifiedSourceForm) (σ : ℂ ≃+* ℂ) :
    (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ =
      exp (2 * log D.invGainFactor) * (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ := by
  have h_norm : ‖σ D.invGainFactor‖ ^ 2 = exp (2 * log D.invGainFactor) := by
    rw [two_mul, exp_add, exp_log (mod_cast D.invGainFactor_pos), ← sq]
    simp
  simp only [normalizedPoincare, LinearMap.smul_apply, map_smul, normSqAt, mul_classSum, ← h_norm]
  exact congrArg _ (funext fun g ↦ weylNormSq_comp_smul _ σ _)

/-- The range of `D.normalizedPoincare s` (the map `s 𝔭`) is the image of the ramified source forms
`D.RamifiedSourceForm` under `D.goodPoincare s = #Ḡ · e₀ s 𝒫`, as the scalars `c_B` and `c_ss⁻¹` in
`𝔭` do not vanish. -/
lemma range_normalizedPoincare (s : D.chosenGL) :
    (D.normalizedPoincare s).range = D.RamifiedSourceForm.map (D.goodPoincare s) := by
  simp [normalizedPoincare, scaledInclusion, LinearMap.range_smul, LinearMap.range_comp,
    D.invGainFactor_pos.ne']

/-- **Theorem A (a).** The source is spanned by forms integral at all finite places with a
squared norm bound for every translate and conjugate of the normalized lift. The threshold
`exp B` covers the short-basis bound; the class factor and the normalization enter separately. -/
theorem span_short_integralRamified_eq_top (B : ℝ) (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
        D.projectedPoincareClassFactor * exp (D.mainAmount - D.m * D.totalRemainder +
          2 * ((∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + log D.invGainFactor) +
          (D.errorUnit + B))} = ⊤ := by
  refine eq_top_mono (span_mono ?_) (D.span_setOf_normSqAt_projectedPoincare_le_eq_top B hB)
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨h_integral, fun s σ ↦ ?_⟩
  rw [D.normSqAt_normalizedPoincare]
  calc
    _ ≤ exp (2 * log D.invGainFactor) * _ :=
      mul_le_mul_of_nonneg_left (h_size s σ) (exp_nonneg _)
    _ = _ := by
      rw [← mul_assoc, mul_comm _ D.projectedPoincareClassFactor, mul_assoc, ← exp_add]
      congr 2
      ring

/-- The rounded form of `span_short_integralRamified_eq_top` bounds the normalized lifts by
the main amount minus the remainder plus `D.f * D.a * D.logB ^ 4`. -/
theorem span_short_integralRamified_eq_top_of_errorUnit :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4)} = ⊤ := by
  refine eq_top_mono (span_mono ?_) D.span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨h_integral, fun s σ ↦ ?_⟩
  have h_error : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 :=
    D.le_of_hasLogBound
  grw [D.normSqAt_normalizedPoincare, h_size s σ, ← exp_add, exp_le_exp]
  linarith [D.log_invGainFactor_le]

end New.Data

end
