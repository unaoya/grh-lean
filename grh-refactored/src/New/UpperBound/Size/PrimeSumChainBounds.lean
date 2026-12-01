module

public import New.JetEstimates.Kernels.GaloisJetBounds
public import New.UpperBound.Size.PrimeLossBounds
public import New.UpperBound.Size.ChainSize
public import New.NumberTheory.Size.PrimeSumRemainder
public import New.ThetaLift.GoodProjectionLifts

/-!
# Chain size bounds from weighted prime sums

The bounds on the prime sums and the lengths of the rows give a bound on the archimedean size of
the column jet and the resulting lift.
-/

@[expose] public section

section SizeBound

open Finset Real

namespace New.Data

open Parameters Stirling

/-- The excess of one lift: `s_∞(a) - s_main ≤ a log (κ̄ M rd_E / 2π) + 1 + (log a) / 2`. Here
`a = D.a` is the product `x b` of the integer scales `x` and `b` of the data `D`, `M = D.M` is the
product of the two primes of the principal level, `rd_E` is the root discriminant of the CM field
`E = D.E`, and `log κ̄` is the mean of `log κ(τ)`, with `κ = D.weight`, over the set `D.Φ` of the
`f = D.f` infinite places of `E`. Further `s_∞(a) = D.jetSize a = log a! + a log (M / Ω)`, with the
period `Ω = P.bigOmega D.towerExp`, and `s_main = D.mainPrimeSum = a (log (a / κ̄) + c₁)`, with `c₁`
the real part of `logDerivMean P.d 1 1`. -/
lemma jetSize_sub_mainPrimeSum_le {P : Parameters} (D : Data P) :
    D.jetSize D.a - D.mainPrimeSum ≤
      D.a * ((∑ τ : D.Φ, log (D.weight τ)) / D.f + log (D.M * D.rootDisc / (2 * Real.pi))) +
        (1 + log D.a / 2) := by
  have stirling : log D.a.factorial ≤ D.a * log D.a - D.a + (1 + log D.a / 2) := by
    have ha : 1 ≤ D.a := D.nat_le_of_hasLogBound
    have h_seq : log D.a.factorial ≤
        1 - log 2 / 2 + D.a * (log D.a - 1) + 2⁻¹ * (log 2 + log D.a) := by
      -- The logarithm of the Stirling sequence is antitone, so it is at most its value at `1`.
      simpa [log_stirlingSeq_formula, log_div, log_mul, log_sqrt, (HasLogBound.pos D).ne', ha]
        using log_stirlingSeq'_antitone D.a.pred.zero_le
    linarith
  -- We have `log Ω = -1 - c₁ + log (2π / rd_E)`, with `c₁` the real part of `logDerivMean P.d 1 1`.
  have period : log (D.M / P.bigOmega D.towerExp) =
      1 + (logDerivMean P.d 1 1).re + log (D.M * D.rootDisc / (2 * Real.pi)) := by
    rw [re_logDerivMean_one, bigOmega]
    -- Expand both logarithms; the terms in `c₁`, `M`, `π` and `rd_E` agree.
    simp [log_div, log_mul, (HasLogBound.pos D).ne']
    ring
  -- The constant `c₁` cancels.
  rw [jetSize, mainPrimeSum, period]
  linarith

/-- The level compensates the excess of the `m` lifts:
`m (s_∞(a) - s_main) - a log N ≤ 32 a log b`. Here `m = D.m` is the number of theta lifts in the
chain, `a = D.a` is the product `x b` of the integer scales `x` and `b` of the data `D`,
`log b = D.logB`, and the level `N = D.N` is a prime. Further
`s_∞(a) = D.jetSize a = log a! + a log (M / Ω)`, with `M = D.M` the product of the two primes of the
principal level and `Ω` the period `New.Parameters.bigOmega` of the field `D.E`, and
`s_main = D.mainPrimeSum` is the expected mean of the prime sums `D.primeSum a τ` over the infinite
places `τ ∈ D.aPlaces`. -/
lemma mul_jetSize_sub_mainPrimeSum_sub_le {P : Parameters} (D : Data P) :
    D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N ≤ 32 * (D.a * D.logB) := by
  set w : ℝ := (∑ τ : D.Φ, log (D.weight τ)) / D.f
  set G : ℝ := log (D.M * D.rootDisc / (2 * Real.pi))
  -- The lower end of the window for `log N`.
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤ log D.N := by
    grw [← D.log_N_mem_Icc_logLevelTarget.1, logLevelTarget]
    linarith
  have h_stirling : D.m * (1 + log D.a / 2) ≤ D.a * D.logB := D.le_of_hasLogBound
  have h_size : G ≤ 23 * D.logB := le_of_abs_le D.abs_log_M_mul_rootDisc_le
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  calc D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N
      ≤ D.m * (D.a * (w + G) + (1 + log D.a / 2)) -
          D.a * (D.m * (w + G) - (G + 15 / 2 * D.logB)) := by
        grw [D.jetSize_sub_mainPrimeSum_le, ← level]
    -- The terms `m a (w + G)` cancel.
    _ = D.m * (1 + log D.a / 2) + D.a * (G + 15 / 2 * D.logB) := by ring
    _ ≤ D.a * D.logB + D.a * (23 * D.logB + 8 * D.logB) := by
        grw [h_stirling, h_size, show (15 / 2 : ℝ) ≤ 8 by norm_num]
    _ = 32 * (D.a * D.logB) := by ring

/-- The level compensates the excess at all `a`-places together:
`#Φ_a (m (s_∞(a) - s_main) - a log N) ≤ 32 f a log b`. Here `Φ_a = D.aPlaces` is a set of infinite
places of `D.E`, `f = D.f` is the number of all infinite places, `s_∞ = D.jetSize` and
`s_main = D.mainPrimeSum`. -/
lemma card_aPlaces_mul_excess_le {P : Parameters} (D : Data P) :
    #D.aPlaces * (D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N) ≤
      32 * (D.f * D.a * D.logB) := by
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  grw [mul_jetSize_sub_mainPrimeSum_sub_le, show #D.aPlaces ≤ D.f from card_le_univ _]
  linarith

/-- The gains add up to the prime sums: over the primes `p < x₁` that do not split in
`K = ℚ(√-d)`, with `d = P.d` and the cut-off `x₁ = D.x₁`,
`2 ∑ gain_p log p = m ∑_{τ ∈ Φ_a} s_fin(a, τ) + m k ∑_τ s_fin(κ(τ), τ)`. Here `gain_p = D.gain p` is
the divisibility at `p` asked of the chain of `m = D.m` theta lifts, `k = D.k` is the rank of the
source of the chain, `κ(τ) = D.weight τ` is the weight at the infinite place `τ` of `D.E`, and
`Φ_a = D.aPlaces` is the set of places `≡ 1` modulo `P.q₀`. The prime sum `D.primeSum y τ` is
`s_fin(y, τ) = ∑_{1 ≤ ν ≤ a} Λ(ν) (1 - χ_K(ν)) (y / ν - κ(-ν τ))₊`, with `a = D.a`. -/
lemma two_mul_sum_gain_mul_log {P : Parameters} (D : Data P) :
    2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      D.m * ∑ τ ∈ D.aPlaces, D.primeSum D.a τ +
        D.m * D.k * ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  -- The gain is zero at split primes, so the sum may run over all primes below `x₁`.
  have h_primes : ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      ∑ p ∈ range ⌈D.x₁⌉₊ with p.Prime, D.gain p * log p := by
    rw [smallNonsplitPrimes, ← filter_filter]
    exact sum_filter_of_ne fun p _ h_ne h_split ↦ h_ne (by simp [D.gain_eq_zero (Or.inl h_split)])
  -- Each prime sum is the sum of its local terms over the same primes.
  have h_aPlaces : ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      ∑ p ∈ range ⌈D.x₁⌉₊ with p.Prime, ∑ τ ∈ D.aPlaces, 2 * D.localPrimeSum p D.a τ * log p :=
    (sum_congr rfl fun τ _ ↦ D.primeSum_eq_sum_localPrimeSum le_rfl τ le_rfl).trans sum_comm
  have h_allPlaces : ∑ τ : D.Φ, D.primeSum (D.weight τ) τ =
      ∑ p ∈ range ⌈D.x₁⌉₊ with p.Prime,
        ∑ τ : D.Φ, 2 * D.localPrimeSum p (D.weight τ) τ * log p :=
    (sum_congr rfl fun τ _ ↦
      D.primeSum_eq_sum_localPrimeSum le_rfl τ D.le_of_hasLogBound).trans sum_comm
  rw [h_primes, h_aPlaces, h_allPlaces, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [gain, localPrimeSumTotal, ← sum_mul, ← mul_sum]
  ring

/-- The prime sums cancel in the exponent of the size bound:
`h_main - m rem + 2 ∑ gain_p log p = m #Φ_a s_main + m k ∑_τ s_∞(κ(τ))`. Write `s_∞ = D.jetSize` for
the size `log j! + j log (M / Ω)` of a derivative of order `j`, `s_fin = D.primeSum` for the prime
sums, `s_main = D.mainPrimeSum` for the expected mean of `s_fin(a, τ)` over `τ ∈ Φ_a = D.aPlaces`,
and `κ(τ) = D.weight τ` for the weight at an infinite place `τ`. Then the main amount is
`h_main = m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, with `m` the number of lifts and `k` the rank of
the source, the total remainder is `rem = ∑_{τ ∈ Φ_a} (s_fin(a, τ) - s_main)`, and
`gain_p = D.gain p` is the divisibility asked at a prime `p < x₁` that does not split in
`ℚ(√-d)`. -/
lemma mainAmount_sub_add_two_mul_sum_gain {P : Parameters} (D : Data P) :
    D.mainAmount - D.m * D.totalRemainder + 2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      D.m * #D.aPlaces * D.mainPrimeSum + D.m * D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ) := by
  simp only [two_mul_sum_gain_mul_log, mainAmount, directionAmount, totalRemainder, sum_sub_distrib,
    sum_const, nsmul_eq_mul]
  ring

/-- The main term `chainSize = m (#Φ_a s_∞(a) + k ∑ τ, s_∞(κ(τ)))` of the size of the chain of `m`
lifts, less the saving `#Φ_a a log N` from the restriction, is at most
`h_main - m rem + 2 ∑ gain_p log p + 32 f a log b`. Here `s_∞ = D.jetSize`, `κ = D.weight`,
`Φ_a = D.aPlaces` is a subset of the `f` infinite places, the level `N` is a prime, and `a = x b`
for the scales `x`, `b`. With `s_fin = D.primeSum`, the main amount is
`h_main = m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` and the total remainder is
`rem = ∑_{τ ∈ Φ_a} (s_fin(a, τ) - D.mainPrimeSum)`. -/
lemma chainSize_sub_le {P : Parameters} (D : Data P) :
    D.chainSize - #D.aPlaces * D.a * log D.N ≤
      D.mainAmount - D.m * D.totalRemainder + 2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p +
        32 * (D.f * D.a * D.logB) := by
  rw [mainAmount_sub_add_two_mul_sum_gain, chainSize]
  linarith [D.card_aPlaces_mul_excess_le]

end New.Data

end SizeBound
