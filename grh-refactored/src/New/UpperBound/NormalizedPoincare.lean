module

public import New.UpperBound.TheoremASpanning
public import New.UpperBound.TheoremAIndex
public import New.UpperBound.Divisibility.LocalDivisibility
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
`c_B` scales the squared norm by `c_B ^ 2`. These two facts give the size and index statements
for the normalized map.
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

/-- The number `c_B = D.invGainFactor` satisfies `log c_B ≤ -∑ gain_p log p + f a log³ b + b`, the
sum taken over the non-split primes `p` below the cut-off `x₁ = D.x₁`. -/
lemma log_invGainFactor_le :
    log D.invGainFactor ≤ -∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit + D.b := by
  have h_ne : ∀ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (p : ℝ) ^ (-D.gainExponent p) ≠ 0 := fun p hp ↦
    zpow_ne_zero _ (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hp).ne_zero)
  -- The level `N` is at least `x₁`, so it has no gain.
  have h_gain : ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, D.gain p * log p := by
    refine sum_subset subset_union_left fun p hp hp_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hp).resolve_left hp_notMem),
      D.gain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  calc log D.invGainFactor = ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, -D.gainExponent p * log p := by
        push_cast [invGainFactor, log_prod h_ne, log_zpow]
        rfl
    _ ≤ ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (-D.gain p + D.allowedLoss p + 1) * log p := by
        gcongr with p
        grw [gainExponent, ← Int.sub_one_lt_floor]
        linarith
    _ = -∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p +
          ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, D.allowedLoss p * log p +
          ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, log p := by
        simp only [h_gain, add_mul, neg_mul, one_mul, sum_add_distrib, sum_neg_distrib]
    _ ≤ -∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit + D.b := by
        grw [sum_allowedLoss_mul_log_le, sum_log_smallNonsplitPrimes_union_le]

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
  · -- If `p` is not in the product, then `g_p = 0`.
    rw [notMem_union, notMem_singleton]
    rintro ⟨h_notMem, hN⟩
    have h_cases : chiK P.d p = 1 ∨ D.x₁ ≤ p :=
      chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
    simp [gainExponent, D.gain_eq_zero h_cases, D.divisibilityError_eq_zero hN h_cases]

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

/-- **Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `p`
and `p`-adic place of `ℂ` and satisfy `‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for all `s`
in the finite group `D.chosenGL` and all automorphisms `σ` of `ℂ`. Here
`s 𝔭 = D.normalizedPoincare s` maps the source to the target, `Θ₁ = D.Θ 1` is the chain of `m = D.m`
lifts for the trivial twist, and `‖·‖_σ²` is the squared norm of the conjugate form. In the bound:
* `main = D.mainAmount` is `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all infinite places
  `τ`, where `k = D.k` is the rank of the source, `κ` the weight, `s_∞ = D.jetSize` the size of a
  derivative of given order and `s_fin = D.primeSum` the prime sum for its divisibility;
* `rem = D.totalRemainder` is `∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`, with the
  main part `s_main = D.mainPrimeSum`;
* `f = D.f` is the number of infinite places, `a = D.a` is the long order `x b`, and
  `log b = D.logB` is the logarithm of the weight `b`. -/
theorem span_short_integralRamified_eq_top :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4)} = ⊤ := by
  refine eq_top_mono (span_mono ?_) D.span_setOf_normSqAt_projectedPoincare_le_eq_top
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨h_integral, fun s σ ↦ ?_⟩
  have h_error : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 :=
    D.le_of_hasLogBound
  grw [D.normSqAt_normalizedPoincare, h_size s σ, ← exp_add, exp_le_exp]
  linarith [D.log_invGainFactor_le]

/-- At `ι`, the rational gain factor has the absolute value of the local gain factor. -/
private lemma normalizedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.RamifiedSourceForm}
    (hφ : ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.1 ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.allowedLoss ι.1 - D.gain ι.1)) (compositeLift ϑ Ψ φ)) :
    D.normalizedPoincare s φ ∈ D.targetLattice.integralVectors ι := by
  let : PadicPlace ι.1 := ι.place
  let c : ℂ := ((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1)
  have h_norm : ‖ιₚ (D.invGainFactor : ℂ)‖ = ‖ιₚ c‖ := by
    simp [c, norm_invGainFactor]
  have h_local := D.zpow_smul_projectedPoincare_mem_integralVectors s hφ
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  have h_integral := mem_integralVectors_targetLattice.1 h_local ϑ hϑ
  rw [LinearMap.map_smul] at h_integral
  simp only [normalizedPoincare, LinearMap.smul_apply, LinearMap.map_smul]
  intro g
  have h_gauge :
      weylGauge D.columnsY (D.lastEntry D.m) g
        ((D.invGainFactor : ℂ) • D.Θ ϑ (D.projectedPoincare s φ) g) =
      weylGauge D.columnsY (D.lastEntry D.m) g
        (c • D.Θ ϑ (D.projectedPoincare s φ) g) := by
    rw [weylGauge_smul, weylGauge_smul, h_norm]
  have h_at :
      weylGauge D.columnsY (D.lastEntry D.m) g (c • D.Θ ϑ (D.projectedPoincare s φ) g) ≤ 1 := by
    simpa only [Rows.apply_eq_evalForm, LinearMap.map_smul] using h_integral g
  simpa only [Rows.apply_eq_evalForm, LinearMap.map_smul] using h_gauge.trans_le h_at

/-- Fix `s` in the finite group `D.chosenGL`. A finite family `y` of target forms
`s 𝔭 φ = D.normalizedPoincare s φ`, with each `φ` a ramified source form integral at every `ι`, has
logarithmic index at most `δ = dim src · 2 · D.errorUnit` in `D.targetLattice`. Here `src` is the
space `D.RamifiedSourceForm`, and `D.errorUnit` is the unit of loss `D.f * D.a * D.logB ^ 3`. -/
lemma indexLe_of_mem_image_normalizedPoincare (s : D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i : Fin n, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.RamifiedSourceForm * (2 * D.errorUnit)) := by
  -- At `ι ∣ p` the map `s 𝔭` takes a submodule of colength `j ≤ err_p D_X` to integral target
  -- forms, `D_X` being the dimension of the space of all source forms. So `e p = D_X err_p` serves,
  -- and `D_X ≤ 2 dim src`.
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun p ↦ finrank ℂ D.SourceForm * D.allowedLoss p)
    (fun p ↦ mul_nonneg (by positivity) (D.allowedLoss_nonneg p)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    simp only [mul_assoc _ (D.allowedLoss _), ← mul_sum]
    grw [sum_allowedLoss_mul_log_le, finrank_sourceForm_le_two_mul]
    push_cast
    exact le_of_eq (by ring)
  let : PadicPlace ι.1 := ι.place
  -- On `S` the chain has valuation at least `gain_p - err_p`, for all twists prime to `p`.
  let j := D.localSourceExponent ι.1
  obtain ⟨hj, h_index, h_gauge⟩ := localSourceModule_spec (D := D) (p := ι.1)
  let A : D.RamifiedSourceForm →ₗ[ι.integers] D.TargetForm :=
    (D.normalizedPoincare s).restrictScalars _
  let M : Submodule ι.integers D.RamifiedSourceForm :=
    D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars _)
  have h_source : ColengthDvd M ((D.targetLattice.integralVectors ι).comap A) (ι.1 ^ j) :=
    h_index.comap _ (fun _ hφ ↦ hφ) fun φ _ hφ ↦
      D.normalizedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦
        h_gauge ϑ Ψ hΨ hϑ φ.val hφ φ.prop
  have h_subset : D.integralRamified ⊆ M := fun φ hφ ↦ hφ ι
  exact ⟨j, M.map A, hj.trans_eq (mul_comm _ _), fun i ↦ Set.image_mono h_subset (hy i),
    h_source.map A le_sup_left (map_comap_le A _)⟩

/-- **Theorem A (b).** A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare s φ`, with
`s` in a set `t` of translates and `φ` in the source `src = D.RamifiedSourceForm` integral at every
`ι`, has logarithmic index at most `δ = #t · dim src · 2 f a log³ b` in the target lattice. -/
theorem indexLe_normalizedPoincare (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.RamifiedSourceForm * (2 * D.errorUnit)) := by
  -- Sort the family by translates; indices add over a union of families.
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul t
    (fun s _ n z ↦ D.indexLe_of_mem_image_normalizedPoincare s) hy

end New.Data

end
