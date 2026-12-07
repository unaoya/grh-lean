module

public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces
public import NumberTheory.NumberFields.General.NumberTheory.EmbeddingsAndDifferent
public import NumberTheory.NumberFields.General.NumberTheory.RootDiscriminant
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Sparse places and bounds for the lower end of the level range -/

open CyclotomicTower NumberFields NumberField Set

@[expose] public section


noncomputable section

open Real (exp log)

/-- A set `T` of infinite places of `P.E s`, viewed in `(ℤ/q₁)ˣ` with `q₁ = P.q₁ s`, is sparse for
the primes up to `L` if for all primes `ℓ ≤ L` and integers `0 < i < j < l₀ s` there are no places
`σ, τ, ρ` in `T`, distinct or not, with `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo the part of
`q₁` prime to `ℓ`. The two signs are independent. -/
def CyclotomicTower.Parameters.IsSparse (P : Parameters) (s L : ℕ) (T : Finset (P.Φ s)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < l₀ s →
    let φ : P.Φ s →* (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ := P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ)
    ¬∃ σ ∈ T, ∃ τ ∈ T, ∃ ρ ∈ T, ∃ ε ε' : ℤˣ,
      (φ (τ / σ)).val = (ε : ℤ) * ℓ ^ i ∧ (φ (ρ / σ)).val = (ε' : ℤ) * ℓ ^ j

/-- The weight at a place is `b` on the selected places and `x b / x₁` elsewhere. -/
def CyclotomicTower.Parameters.placeWeight (P : Parameters) {s : ℕ}
    (T : Finset (P.Φ s)) (x x₁ b : ℕ) (τ : P.Φ s) : ℕ :=
  if τ ∈ T then b else x * b / x₁

/-- The logarithm of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, the lower end of the
range for the level. Here `κ̄` is the geometric mean of the weights `κ τ` over the infinite
places `τ` of `E = P.E s`, `rd_E` is the root discriminant of `E`, and `logB = log b`. -/
def CyclotomicTower.Parameters.logLevelMin (P : Parameters) (s m : ℕ) (κ : P.Φ s → ℕ) (M : ℕ) (logB : ℝ) : ℝ :=
  m * ((∑ τ : P.Φ s, log (κ τ)) / Core.numInfPlaces (P.E s)) +
    (m - 1) * log (M * rootDiscr (P.E s) / (2 * Real.pi)) - 15 / 2 * logB

/-- Predecessor of the base-`b` exponent of an exact positive power. -/
def CyclotomicTower.rankPowerIndex (b r : ℕ) : ℕ := (Nat.log b r).pred

namespace CyclotomicTower

open Real Module

/-- If a positive integer `c` lies in the different of the number field `K`, then the root
discriminant of `K` lies between `1` and `c`. -/
lemma rootDiscr_mem_Icc {K : Type*} [Field K] [NumberField K] {c : ℕ} (hc : c ≠ 0)
    (h_mem : (c : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)) : rootDiscr K ∈ Icc (1 : ℝ) c := by
  refine ⟨one_le_rootDiscr K, ?_⟩
  -- the norm of the different is `|discr K|`, and it divides the norm `c ^ [K : ℚ]` of `c`
  have h_dvd : (discr K).natAbs ∣ c ^ finrank ℚ K := by
    rw [← absNorm_differentIdeal K (𝓞 K), ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h_mem)
  have h_le : |(discr K : ℝ)| ≤ (c : ℝ) ^ (finrank ℚ K : ℝ) := by
    rw [rpow_natCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.le_of_dvd (by positivity) h_dvd
  rw [rootDiscr_def, Int.cast_abs, rpow_inv_le_iff_of_pos (by positivity) c.cast_nonneg
    (mod_cast finrank_pos)]
  exact h_le

/-- If real numbers `κ i`, indexed by a nonempty finite type, lie in `[1, exp L]`, then the mean of
their logarithms lies in `[0, L]`. -/
lemma sum_log_div_card_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ} {L : ℝ}
    (hκ : ∀ i : ι, κ i ∈ Icc 1 (exp L)) :
    (∑ i : ι, log (κ i)) / Fintype.card ι ∈ Icc 0 L := by
  have h_log (i : ι) : log (κ i) ∈ Icc 0 L :=
    ⟨log_nonneg (hκ i).1, (log_le_iff_le_exp (zero_lt_one.trans_le (hκ i).1)).2 (hκ i).2⟩
  rw [← Fintype.expect_eq_sum_div_card]
  exact ⟨Finset.expect_nonneg fun i _ ↦ (h_log i).1,
    Finset.expect_le Finset.univ_nonempty fun i _ ↦ (h_log i).2⟩

/-- If `b = exp L` with `L ≥ 7`, `M` lies in `[b ^ 20, b ^ 22]` and `R` lies in `[1, b]`, then
`M R / 2π` lies in `[b ^ 19, b ^ 23]`; the bounds are stated for the logarithm. -/
lemma log_mul_div_two_pi_mem_Icc {M R L : ℝ} (hL : 7 ≤ L) (hM : M ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (hR : R ∈ Icc 1 (exp L)) : log (M * R / (2 * π)) ∈ Icc (19 * L) (23 * L) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR.1
  have hπ_pos : 0 < 2 * π := by positivity
  have hM_log : log M ∈ Icc (20 * L) (22 * L) :=
    ⟨by simpa [← exp_nat_mul] using log_le_log (by positivity) hM.1,
      by simpa [← exp_nat_mul] using log_le_log hM_pos hM.2⟩
  have hR_log : log R ∈ Icc 0 L :=
    ⟨log_nonneg hR.1, (log_le_iff_le_exp hR_pos).2 hR.2⟩
  have hπ_log : log (2 * π) ∈ Icc 0 L :=
    ⟨log_nonneg (by linarith [two_le_pi]),
      (log_le_iff_le_exp hπ_pos).2 (by linarith [pi_le_four, add_one_le_exp L])⟩
  rw [log_div (mul_ne_zero hM_pos.ne' hR_pos.ne') hπ_pos.ne', log_mul hM_pos.ne' hR_pos.ne']
  exact ⟨by linarith [hM_log.1, hR_log.1, hπ_log.2],
    by linarith [hM_log.2, hR_log.2, hπ_log.1]⟩

open CyclotomicTower.Parameters in
/-- The bounds `m log b ≤ log N₋ ≤ 24 m log b` for `log N₋ = P.logLevelMin s m κ M L`, the logarithm
of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, where `b = exp L`. The parameters `P`
consist of a modulus `q₀` and a prime `d = P.d`. The index `s` selects the multiple `q₁ = P.q₁ s` of
`q₀` and the field `E = K(ζ_{q₁})` over `K = ℚ(√-d)`, whose infinite places form the type `P.Φ s`.
Further `κ̄` is the geometric mean of the weights `κ` over these places, and `rd_E` is the root
discriminant of `E`, which is at most `q₁ d`. The hypotheses are `L ≥ 7`, `m ≥ 2`, weights in
`[1, b]`, `M` in `[b ^ 20, b ^ 22]` and `q₁ d ≤ b`. -/
lemma _root_.CyclotomicTower.Parameters.logLevelMin_mem_Icc (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (h_conductor_le : (P.q₁ s * P.d : ℕ) ≤ exp L) :
    P.logLevelMin s m κ M L ∈ Icc (m * L) (24 * m * L) := by
  have hm_real : (2 : ℝ) ≤ m := mod_cast hm
  have hm_sub : (0 : ℝ) ≤ m - 1 := by linarith
  have h_rootDiscr : rootDiscr (P.E s) ∈ Icc (1 : ℝ) (P.q₁ s * P.d : ℕ) :=
    rootDiscr_mem_Icc (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero) P.conductor_mem_differentIdeal
  set logMean : ℝ := (∑ τ : P.Φ s, log (κ τ)) / Fintype.card (P.Φ s)
  set logScaled : ℝ := log (M * rootDiscr (P.E s) / (2 * π))
  obtain ⟨h_mean_lower, h_mean_upper⟩ : logMean ∈ Icc 0 L := sum_log_div_card_mem_Icc hκ
  obtain ⟨h_scaled_lower, h_scaled_upper⟩ : logScaled ∈ Icc (19 * L) (23 * L) :=
    log_mul_div_two_pi_mem_Icc hL hM (Icc_subset_Icc_right h_conductor_le h_rootDiscr)
  change m * logMean + (m - 1) * logScaled - 15 / 2 * L ∈ Icc (m * L) (24 * m * L)
  constructor
  · calc m * L ≤ m * 0 + (m - 1) * (19 * L) - 15 / 2 * L := by nlinarith
      _ ≤ m * logMean + (m - 1) * logScaled - 15 / 2 * L := by gcongr
  · calc m * logMean + (m - 1) * logScaled - 15 / 2 * L
      _ ≤ m * L + (m - 1) * (23 * L) - 15 / 2 * L := by gcongr
      _ ≤ 24 * m * L := by linarith

end CyclotomicTower

end
