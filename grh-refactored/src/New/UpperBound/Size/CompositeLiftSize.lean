module

public import New.ThetaLift.ChainDatumExpansion
public import New.ThetaLift.GoodProjectionLifts
public import New.UpperBound.Size.ChainSize
public import New.AutomorphicForm.GoodProjection
public import New.ThetaLift.RowChain
public import New.NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm
public import New.NumberTheory.Fields.FieldSizes.JetSizeBound
public import New.NumberTheory.Size.PrimeSumBounds
public import New.AutomorphicForm.ClassCounts.ClassNumberBounds
public import New.NumberTheory.Size.PrimeLossBounds
public import New.AutomorphicForm.ClassCounts.ClassCount
public import New.NumberTheory.Size.PrimeSumRemainder
public import New.JetEstimates.Kernels.GaloisJetBounds

/-!
# Archimedean bounds for restricted chains and composite lifts

The prime sums bound the archimedean size of the chain after restriction to `Y_m`.
Expanding the glued tensor as a chain datum yields the bound for the composite lift.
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

section SizeBound

open Finset Matrix Real

namespace New.Data

open Parameters Stirling

section

variable {P : Parameters} (D : Data P)

/-- For every embedding `σ` of `ℂ`, the squared norm of `σ` of the value at `h` of the restriction
of `φ` to `Y_m` is at most `exp (x ^ 70) N ^ (-∑ τ, n_τ)` times that of `σ` of the value of `φ` at
`D.borderU h = diag (h, 1)`. Here `weylNormSq` is the squared norm for the Gram matrix of the Weyl
module, `x = D.x` is the large integer `D.natX` that sets the scale of the data `D`, and
`n_τ = D.branchExponent τ` is the sum of the entries of the weight on `X_m` at `τ` minus that of the
weight on `Y_m`. -/
lemma weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) (φ : D.FormX D.m) (h : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (D.restrictToY φ).val h) ≤
      Real.exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * Real.log D.N) *
        weylNormSq (σ ∘ φ.val (D.borderU h)) := by
  -- As `|σ τ π̄|² = N`, the scalar `c` in `restrictToY` has squared modulus `N ^ (-∑ τ, n_τ)`.
  -- The matrix `branching` has integer entries, so it commutes with `σ`, and it multiplies
  -- `weylNormSq` by at most `exp (x ^ 70)`.
  let c : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have log_π (τ : D.Φ) : 2 * Real.log ‖weightEmbedding σ τ D.piN‖ = Real.log D.N := by
    have h_pi : (D.piN : D.E) * star (D.piN : D.E) = D.N := by exact_mod_cast D.piN_mul_star
    have h_mul : ‖weightEmbedding σ τ ((D.piN : D.E) * star (D.piN : D.E))‖ = (D.N : ℝ) := by
      rw [h_pi, map_natCast, Complex.norm_natCast]
    -- the embeddings commute with conjugation, so the left side is `‖π‖ ^ 2`
    have h_sq : ‖weightEmbedding σ τ D.piN‖ ^ 2 = (D.N : ℝ) := by
      simpa [← sq, -RingHom.coe_comp] using h_mul
    simpa [Real.log_pow] using congrArg Real.log h_sq
  have res_eq : weylNormSq (σ ∘ (D.restrictToY φ).val h) =
      ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) :=
    (weylNormSq_comp_smul _ σ c).trans (by simp [c, Function.comp_def, σ.map_mulVec])
  have log_c : Real.log (‖σ c‖ ^ 2) = -((∑ τ, D.branchExponent τ : ℝ) * Real.log D.N) := by
    have h_norm_c : ‖σ c‖ = ∏ τ : D.Φ, ‖weightEmbedding σ τ D.piN‖ ^ (-D.branchExponent τ) := by
      simp [c, starRingEnd_apply (R := D.E)]
    rw [h_norm_c, Real.log_pow, Real.log_prod fun τ _ ↦ zpow_ne_zero _ (by simp), mul_sum,
      sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [Real.log_zpow, mul_left_comm, Nat.cast_ofNat, log_π τ, Int.cast_neg, neg_mul]
  calc
    _ = ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) := res_eq
    _ ≤ ‖σ c‖ ^ 2 * (Real.exp (D.x ^ 70) * weylNormSq (σ ∘ φ.val (D.borderU h))) := by
      grw [D.isBranchingMap_branching.weylNormSq_le]
    _ ≤ _ := by
      grw [← mul_assoc, Real.le_exp_of_log_le log_c.le, ← Real.exp_add, neg_add_eq_sub]
      exact weylNormSq_nonneg _

end

/-! ### The terms and the restriction -/

/-- Let `X_j`, `Y_m` be the hermitian spaces over the CM field `E = D.E` of the chain of `m = D.m`
theta lifts; `Gf` denotes finite adelic points of their unitary groups and `D.FormX j` the forms on
`X_j`. Let `Ψ` be a weak chain datum for the trivial twist: coefficients of translates of the vacuum
function whose sum is invariant, with `∑ t, |σ (Ψ t)| ≤ exp (D.x ^ 60)` among the conditions.
`restrictedChain TameChar.one Ψ φ` lifts the form `φ` from `X_0` to `X_m` with these translates,
combines the results by `Ψ` and restricts to `Y_m`. If the values of `σ φ` have squared norm at most
`exp B`, then those of the `σ`-conjugate of the lift have squared norm at most `exp (B + β)`, where
`β = h_main - m rem + 2 ∑ gain_p log p + f a log³ b`. Here `h_main = D.mainAmount` is a difference
of archimedean sizes and prime sums, and `rem = D.totalRemainder` one of prime sums and their
expected mean `D.mainPrimeSum`, `gain_p` is the divisibility asked at a prime `p < D.x₁` that does
not split in `ℚ(√-d)`, `f` is the number of infinite places of `E`, and `a = x b` for the scales
`x`, `b`. -/
lemma weylNormSq_restrictedChain_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  let ψ : D.FormX D.m := chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ
  have h_chain : weylNormSq (σ ∘ ψ.val (D.borderU y)) ≤
      exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50)) :=
    weylNormSq_chainCombination_le hΨ hB (D.borderU y)
  have h_rest : exp (70 * D.logX) + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * exp (30 * D.logX) + exp (60 * D.logX) + D.m * exp (50 * D.logX)) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 :=
    D.le_of_hasLogBound
  have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
  calc weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y)
    _ ≤ exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
        weylNormSq (σ ∘ ψ.val (D.borderU y)) :=
      D.weylNormSq_restrictToY_le σ ψ y
    _ ≤ exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N) *
        exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
          2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50)) := by
      grw [sum_branchExponent, h_chain]
    _ ≤ exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      simp only [hx]
      push_cast
      linarith [D.sum_rowSizeSum_le, D.chainSize_sub_le]

/-- **Size of the composite lift.** Let `Ψ` be a chain datum for the trivial twist and `σ` an
automorphism of `ℂ`. `compositeLift TameChar.one Ψ φ` lifts the form `φ` from the hermitian space
`X_0` over `E = D.E` to `X_m` by `m = D.m` theta lifts, with the glued tensor as Schwartz data, and
restricts to `Y_m`; `Gf` denotes finite adelic points. If the values of `σ φ` have squared norm at
most `exp B`, then those of the `σ`-conjugate of the lift have squared norm at most `exp (B + β)`,
where `β = h_main - m rem + 2 ∑ gain_p log p + f a log³ b`. Here `h_main = D.mainAmount` is a
difference of archimedean sizes and prime sums, and `rem = D.totalRemainder` one of prime sums and
their expected mean `D.mainPrimeSum`, `gain_p` is the divisibility asked at a prime `p < D.x₁` that
does not split in `ℚ(√-d)`, `f` is the number of infinite places of `E`, and `a = x b` for the
scales `x`, `b`. -/
theorem weylNormSq_compositeLift_le {P : Parameters} {D : Data P}
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  obtain ⟨h_weak, h_eq⟩ := hΨ.expandedChainDatum_spec
  rw [h_eq φ]
  exact weylNormSq_restrictedChain_le h_weak hB y

end New.Data

end SizeBound
