module

public import New.NumberTheory.Twists.TameCharacters

/-!
# Sizes of the data

This file proves size estimates for admissible data `D : Data P`: for the scales, the ranks, the
field and the primes. The table recalls the main sizes, including those proved in the imported
files. Each quantity has bounds `exp l ≤ F` and `|F| ≤ exp l'` that instance search finds and
carries through sums, products and powers; `le_of_hasLogBound` proves `F ≤ G` by comparing the upper
exponent of `F` with the lower exponent of `G`, using the inequalities between the scales.

| quantity | size proved | degree in `x` |
|---|---|---|
| `s`, `l₀` | `s ≤ 32 log x`, `27 s < l₀ ≤ 81 s` | `0` |
| `log x₁`, `log b` | `(log x₁)⁶ ≤ log b`, `(log b)¹⁰⁰ ≤ x` | `≤ 1 / 100` |
| `m` | `[√x, 2 √x]` | `1 / 2` |
| `k`, `r`, `t` | `r` in `[x⁵, 3 x⁵]`, `k ≤ r ≤ 2 k`, `t = 5 r` | `5` |
| `n_m` | `k + m (t + 1)` | `11 / 2` |
| `2 ^ s`, `f`, `q₁` | `x¹¹ ≤ m ^ 22 = 2 ^ s ≤ f ≤ q₁ ≤ x¹²` | `11`; the upper bound is rounded up |
| `rootDisc`, `1 / Ω` | `[x¹⁰, x¹²]`, `[1, x¹³]` | `11`; the bounds are rounded |
| the gap `Δ = D.gap` | `2 r⁸` | `40` |
| `x₁` | `x ^ 10⁶ ≤ x₁` | at least `10⁶` |
| `b`, `a = x b`, the weights `κ` | `x₁ ^ 10⁶ ≤ b`, `a / x₁ ≤ κ ≤ b` | |
| `M = p₀ p₁` | `[b²⁰, b²²]` | |
| `N` | `log N` in `[m log b, 30 m log b]` | |

Notions from other files:
* `Data P`: admissible data over the parameters `P`; among its fields are the logarithms `logX`,
  `logX₁`, `logB` of the scales `x`, `x₁`, `b`, the numbers `m`, `r`, `towerExp` (the `s` of the
  table), the primes `levelPrime 0`, `levelPrime 1` and the level `N`.
* `D.E`: the CM field `K(ζ_{q₁})` over `K = ℚ(√-d)`, with `D.f` infinite places and root
  discriminant `rd_E = D.rootDisc`.
* `P.bigOmega s`: the real number `Ω = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

open Real Set Parameters

variable {P : Parameters} (D : Data P)

/-- The class number `h_E` of the CM field `E` of admissible data satisfies `log h_E ≤ x ^ 30`,
where `x = exp logX` is the length of the prime sum. -/
lemma log_classNumber_le : log (NumberField.classNumber D.E) ≤ D.x ^ 30 := by
  -- `h_E ≤ (2 ^ n |d_E|) ^ (n + 1)` with degree `n = 2 f` and `|d_E| = rd_E ^ (2 f)`.
  have h_discr : ((NumberField.discr D.E).natAbs : ℝ) = (D.rootDisc ^ D.f) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_discr_eq_rootDiscr_pow]
  have h_bound : (NumberField.classNumber D.E : ℝ) ≤
      (2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1) := by
    rw [f, ← finrank_eq_two_mul_card_infinitePlace, ← h_discr]
    exact_mod_cast classNumber_le D.E
  -- The last step compares sizes: `f ≤ x¹²` and `log rd_E ≤ 12 log x`.
  calc _ ≤ log ((2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1)) :=
        log_le_log (mod_cast NumberField.classNumber_pos D.E) h_bound
    _ ≤ D.x ^ 30 := D.le_of_hasLogBound

/-! ### Weights

The bounds `a / x₁ ≤ κ ≤ b` and `κ + x⁴² ≤ 2 b` for the weight `κ = D.weight σ` are the imported
lemmas `weight_mem_Icc`, `weight_le_b` and `weight_add_x_pow_le_two_mul_b`; those for the sequence
`D.shiftedWeight` are `shiftedWeight_mem_Icc` and `log_shiftedWeight_le`. -/

/-! ### Primes, levels and the number `Ω`

The bound `b²⁰ ≤ M ≤ b²²` is `M_mem_Icc`; the range for the level is `logLevelTarget_mem_Icc`,
`log_N_mem_Icc_logLevelTarget` and `log_N_mem_Icc`. How the three primes split in `E` is in
`CyclotomicTower.Parameters.star_mem_iff_notMem`, `CyclotomicTower.Parameters.intValuation_eq_of_mul_star` and
`New.Data.q_eq_levelPrime`. -/

/-- Each of the two prime factors `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` of the number
`M = p₀ p₁` of admissible data exceeds `b²` and is smaller than the prime `N` (the level). -/
lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N :=
  ⟨D.lt_of_hasLogBound, D.lt_of_hasLogBound⟩

/-- For the exponent `s = D.towerExp` of admissible data, the real number
`Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E` is at most `1`. Here `γ` is Euler's
constant, `χ_K` the quadratic character of `K = ℚ(√-d)` and `rd_E` the root discriminant of the
field `E = P.E s`, a cyclotomic extension of `K`. -/
lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by
  -- Instance search knows the upper bound `|Ω| ≤ exp 0`.
  simpa using le_of_abs_le (D.hasLogUpper_iff.1
    (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))

/-- For admissible data `D` over the parameters `P`, `20 log b ≤ log (M / Ω) ≤ 23 log b`. -/
lemma log_M_div_bigOmega_mem_Icc :
    log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  have h_lower : D.b ^ 20 ≤ D.M / P.bigOmega D.towerExp :=
    D.M_mem_Icc.1.trans (le_div_self (by positivity) bigOmega_pos D.bigOmega_le_one)
  -- By sizes: `M ≤ b²²` and `1 / Ω ≤ x¹³`.
  have h_upper : D.M / P.bigOmega D.towerExp ≤ D.b ^ 23 := D.le_of_hasLogBound
  constructor
  · simpa using log_le_log (by positivity) h_lower
  · simpa using log_le_log (HasLogBound.pos D) h_upper

/-- For an integer `y ≤ a` the quantity `s_∞(y) = D.jetSize y = log y! + y log (M / Ω)` satisfies
`20 y log b ≤ s_∞(y) ≤ 25 y log b`. Here `M = D.M = p₀ p₁` is the principal level, a product of two
primes in `[b¹⁰, b¹¹]`, `Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1, χ_K)) 2π / rd_E` with `γ`
Euler's constant and `rd_E` the root discriminant of `E`, and `log b = D.logB`. -/
lemma jetSize_mem_Icc {y : ℕ} (hya : y ≤ D.a) :
    D.jetSize y ∈ Set.Icc (20 * y * D.logB) (25 * y * D.logB) := by
  have h_fact : log y.factorial ≤ y * (2 * D.logB) := by
    have ha : (D.a : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
    calc log y.factorial ≤ log ((D.b ^ 2) ^ y) := by
          gcongr
          grw [Nat.factorial_le_pow, Nat.cast_pow, hya, ha]
      _ = y * (2 * D.logB) := by simp
  obtain ⟨h_log_lower, h_log_upper⟩ :
      log (D.M / P.bigOmega D.towerExp) ∈ Set.Icc (20 * D.logB) (23 * D.logB) :=
    D.log_M_div_bigOmega_mem_Icc
  have h_lower : y * (20 * D.logB) ≤ y * log (D.M / P.bigOmega D.towerExp) := by gcongr
  have h_upper : y * log (D.M / P.bigOmega D.towerExp) ≤ y * (23 * D.logB) := by gcongr
  rw [jetSize]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

/-- For admissible data `D`, `|log (M rd_E / 2π)| ≤ 23 log b`. Here `b = exp D.logB` is the largest
scale, `M = p₀ p₁` is the product of the two distinct primes `pᵢ = D.levelPrime i`, which lie in
`[b¹⁰, b¹¹]`, and `rd_E = D.rootDisc` is the root discriminant of the CM field `E` of the data. -/
lemma abs_log_M_mul_rootDisc_le : |log (D.M * D.rootDisc / (2 * π))| ≤ 23 * D.logB := by
  -- By sizes: `b²⁰ ≤ M ≤ b²²` and `x¹⁰ ≤ rd_E ≤ x¹²`.
  have h_lower : 1 ≤ D.M * D.rootDisc / (2 * π) := D.le_of_hasLogBound
  have h_upper : D.M * D.rootDisc / (2 * π) ≤ D.b ^ 23 := D.le_of_hasLogBound
  rw [abs_of_nonneg (log_nonneg h_lower)]
  simpa using log_le_log (one_pos.trans_le h_lower) h_upper

end New.Data
