module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums

/-!
# Bounds for the size of the prime sums

Regrouping the contributing prime powers gives the bounds on the weighted sum.
-/

open ClassField NumberFields

@[expose] public section


noncomputable section

namespace ThetaFunction

open Nat ArithmeticFunction Finset Real
open scoped Classical

/-- For `y ≤ a` and `x₁ ≤ t`, a weight `w ≥ a / x₁` gives `(y / t - w)₊ = 0`. -/
lemma posPart_div_sub_weight_eq_zero {a : ℕ} {x₁ : ℝ} (hx : 0 < x₁)
    {y t : ℝ} (hy : y ≤ a) (ht : x₁ ≤ t) {w : ℕ} (hw : (a : ℝ) / x₁ ≤ w) :
    (y / t - w)⁺ = 0 := by
  have ht_pos : 0 < t := hx.trans_le ht
  refine posPart_eq_zero.2 (sub_nonpos.2 ?_)
  calc y / t ≤ a / t := by gcongr
    _ ≤ a / x₁ := by gcongr
    _ ≤ w := hw

variable {Φ : Type*} [Mul Φ]
variable (d : ℕ) [Fact d.Prime] (placeOfInt : ℤ → Φ) (weight : Φ → ℕ)

/-- At a prime `p`, the local sum is `∑_{e ≥ 1} (1 - χ_K(p^e)) / 2 ·
(y / p^e - κ(-p^e σ))₊`. Here `χ_K = chiK d` and `-p^e σ` denotes the product of
`placeOfInt (-p^e)` with `σ`. -/
lemma localPrimeSum_eq_tsum {p : ℕ} (hp : p.Prime) (y : ℝ) (σ : Φ) :
    localPrimeSum d p (fun e ↦ placeOfInt (-p ^ e)) weight y σ =
      ∑' e : ℕ, (1 - chiK d (p ^ (e + 1))) / 2 *
        (y / p ^ (e + 1) - weight (placeOfInt (-p ^ (e + 1)) * σ))⁺ := by
  have : Fact p.Prime := ⟨hp⟩
  -- The term `e = 0` vanishes, so the sum can be shifted by one.
  have h_shift (g : ℕ → ℝ) (hg : g 0 = 0) : ∑' e, g e = ∑' e, g (e + 1) :=
    (succ_injective.tsum_eq fun e he ↦ by cases e <;> simp_all).symm
  rw [localPrimeSum, ← tsum_mul_left, h_shift _ (by simp [mem_positivePartnerExponents])]
  refine tsum_congr fun e ↦ ?_
  rw [map_pow, Int.cast_pow, one_sub_chiK_pow_div_two]
  split_ifs <;> simp

/-- Group the weighted prime sum for `y ≤ a` into the terms `2 s_p(y, σ) log p` for primes below
`U`. For weights `κ ≥ a / x₁` and `U ≥ x₁`, all summands with `ν ≥ U` vanish. -/
lemma primeSum_eq_sum_localPrimeSum {a : ℕ} {x₁ : ℝ} (hx : 0 < x₁) (ha : ⌈x₁⌉₊ ≤ a)
    (h_weight : ∀ τ, (a : ℝ) / x₁ ≤ weight τ)
    {U : ℕ} (hU : ⌈x₁⌉₊ ≤ U) {y : ℝ} (σ : Φ) (hy : y ≤ a) :
    weightedPrimeSum d a placeOfInt weight y σ = ∑ p ∈ range U with p.Prime,
      2 * localPrimeSum d p (fun e ↦ placeOfInt (-p ^ e)) weight y σ * Real.log p := by
  -- The summand `G` is supported on prime powers below `x₁`; group it by the prime.
  let G (ν : ℕ) : ℝ := Λ ν * (1 - chiK d ν) * (y / ν - weight (placeOfInt (-ν) * σ))⁺
  have h_large (ν : ℕ) (hν : ⌈x₁⌉₊ ≤ ν) : G ν = 0 := by
    simp only [G, posPart_div_sub_weight_eq_zero hx hy (ceil_le.1 hν) (h_weight _), mul_zero]
  have h_summable : Summable G :=
    summable_of_ne_finset_zero (s := range ⌈x₁⌉₊) fun ν hν ↦ h_large ν (by simpa using hν)
  -- `G` vanishes outside `Icc 1 a`, as `Λ 0 = 0` and `⌈x₁⌉₊ ≤ a`.
  have h_outside (ν : ℕ) (hν : ν ∉ Finset.Icc 1 a) : G ν = 0 := by
    obtain rfl | h_pos := ν.eq_zero_or_pos
    · simp [G]
    · have ha_lt : a < ν := by
        by_contra! hν_le
        exact hν (Finset.mem_Icc.2 ⟨h_pos, hν_le⟩)
      exact h_large ν (ha.trans ha_lt.le)
  have h_support : Function.support G ⊆ {ν | IsPrimePow ν} := by simp +contextual [G, vonMangoldt]
  -- The powers of `p` contribute `2 s_p(y, σ) log p`, as `Λ (p ^ e) = log p`.
  have h_prime (p : ℕ) (hp : p.Prime) :
      2 * localPrimeSum d p (fun e ↦ placeOfInt (-p ^ e)) weight y σ * Real.log p =
        ∑' e : ℕ, G (p ^ (e + 1)) := by
    rw [localPrimeSum_eq_tsum d placeOfInt weight hp, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun e ↦ ?_
    simp only [G, vonMangoldt_apply_pow e.succ_ne_zero, vonMangoldt_apply_prime hp, cast_pow]
    ring
  calc
    weightedPrimeSum d a placeOfInt weight y σ = ∑ ν ∈ .Icc 1 a, G ν := by
      simp [weightedPrimeSum, LegendrePrimeSum.lambdaKResidueClass, G, Unique.eq_default]
    _ = ∑' ν, G ν := (tsum_eq_sum h_outside).symm
    _ = ∑' (p : Primes) (e : ℕ), G (p ^ (e + 1)) :=
      tsum_eq_tsum_primes_of_support_subset_prime_powers h_summable h_support
    _ = ∑ p ∈ range U with p.Prime, ∑' e, G (p ^ (e + 1)) := by
      rw [← sum_subtype_eq_sum_filter]
      refine tsum_eq_sum fun p hp ↦ (tsum_congr fun e ↦ h_large _ ?_).trans tsum_zero
      exact (hU.trans (not_lt.1 fun h ↦ hp (mem_subtype.2 (mem_range.2 h)))).trans
        (Nat.le_self_pow e.succ_ne_zero _)
    _ = ∑ p ∈ range U with p.Prime,
        2 * localPrimeSum d p (fun e ↦ placeOfInt (-p ^ e)) weight y σ * Real.log p :=
      sum_congr rfl fun p hp ↦ (h_prime p (mem_filter.1 hp).2).symm

variable [Fintype Φ]

/-- The sum of the local terms at the weights of the places is nonnegative. -/
lemma localPrimeSumTotal_nonneg (p : ℕ) :
    0 ≤ localPrimeSumTotal d p (fun e ↦ placeOfInt (-p ^ e)) weight := by
  refine sum_nonneg fun σ _ ↦ mul_nonneg (piPrimeValuation_pos d p).le (tsum_nonneg fun e ↦ ?_)
  positivity

/-- For weights in `[a / x₁, a]` and a finite set of primes `T`, the contribution
`∑_{p ∈ T} 2 F(p) log p` is at most the sum of the weighted prime sums at the weights
of all places. Here `F(p) = ∑_σ s_p(κ(σ), σ)`. -/
lemma sum_localPrimeSumTotal_mul_log_le {a : ℕ} {x₁ : ℝ} (hx : 0 < x₁) (ha : ⌈x₁⌉₊ ≤ a)
    (h_weight : ∀ τ, (a : ℝ) / x₁ ≤ weight τ) (h_upper : ∀ τ, (weight τ : ℝ) ≤ a)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, 2 • (localPrimeSumTotal d p (fun e ↦ placeOfInt (-p ^ e)) weight * Real.log p) ≤
      ∑ τ : Φ, weightedPrimeSum d a placeOfInt weight (weight τ) τ := by
  -- The cutoff includes every prime of `T` and reaches the threshold for equality.
  let U := (T.sup id).succ ⊔ ⌈x₁⌉₊
  have h_sup_lt : T.sup id < U := (Nat.lt_succ_self _).trans_le le_sup_left
  have h_threshold : ⌈x₁⌉₊ ≤ U := le_sup_right
  have h_subset : T ⊆ {p ∈ range U | p.Prime} := fun p hp ↦ by
    simpa [hT p hp] using (le_sup (f := id) hp).trans_lt h_sup_lt
  have h_prime_sum (τ : Φ) : weightedPrimeSum d a placeOfInt weight (weight τ) τ =
      ∑ p ∈ range U with p.Prime,
        2 * localPrimeSum d p (fun e ↦ placeOfInt (-p ^ e)) weight (weight τ) τ * Real.log p :=
    primeSum_eq_sum_localPrimeSum d placeOfInt weight hx ha h_weight h_threshold τ (h_upper τ)
  calc
    ∑ p ∈ T, 2 • (localPrimeSumTotal d p (fun e ↦ placeOfInt (-p ^ e)) weight * Real.log p)
        ≤ ∑ p ∈ range U with p.Prime,
            2 • (localPrimeSumTotal d p (fun e ↦ placeOfInt (-p ^ e)) weight * Real.log p) :=
      sum_le_sum_of_subset_of_nonneg h_subset fun p _ _ ↦
        nsmul_nonneg (mul_nonneg (localPrimeSumTotal_nonneg d placeOfInt weight p) (Real.log_natCast_nonneg p)) 2
    _ = ∑ τ : Φ, weightedPrimeSum d a placeOfInt weight (weight τ) τ := by
      simp only [h_prime_sum, localPrimeSumTotal, sum_mul, smul_sum, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
      exact sum_comm

end ThetaFunction

end
