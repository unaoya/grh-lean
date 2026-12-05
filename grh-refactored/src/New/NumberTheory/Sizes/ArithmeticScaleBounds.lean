module

public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelN.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts

/-!
# Arithmetic scale bounds

The class number estimate uses the root discriminant and the number of infinite places.
The logarithmic bounds compare a level and a period or discriminant against an exponential scale.
For admissible data, the imported size estimates specialize them using the scales below.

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

open NumberFields

@[expose] public section

namespace NumberFields

open Real NumberField InfinitePlace

/-- Transfer an upper bound for the logarithm of the discriminant bound to the logarithm of the
class number of a totally complex field. The bound uses `[E : ℚ] = 2f` and
`|disc E| = rd_E^(2f)`, with `f` the number of infinite places. -/
lemma log_classNumber_le {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E] {x : ℝ}
    (h_size : let f := Core.numInfPlaces E
      Real.log ((2 ^ (2 * f) * (rootDiscr E ^ f) ^ 2) ^ (2 * f + 1)) ≤ x ^ 30) :
    Real.log (NumberField.classNumber E) ≤ x ^ 30 := by
  have h_discr : ((NumberField.discr E).natAbs : ℝ) = (rootDiscr E ^ Core.numInfPlaces E) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_discr_eq_rootDiscr_pow]
  have h_bound : (NumberField.classNumber E : ℝ) ≤
      (2 ^ (2 * Core.numInfPlaces E) * (rootDiscr E ^ Core.numInfPlaces E) ^ 2) ^
        (2 * Core.numInfPlaces E + 1) := by
    rw [← finrank_eq_two_mul_card_infinitePlace, ← h_discr]
    exact_mod_cast classNumber_le E
  exact (log_le_log (mod_cast NumberField.classNumber_pos E) h_bound).trans h_size

end NumberFields

namespace Real

/-- If the positive period `Ω` is at most one and
`exp(L)^20 ≤ M ≤ Ω · exp(L)^23`, then `log(M / Ω) ∈ [20L, 23L]`. -/
lemma log_M_div_bigOmega_mem_Icc {M Ω L : ℝ} (hΩ : 0 < Ω) (hΩ_upper : |Ω| ≤ 1)
    (hM : exp L ^ 20 ≤ M) (h_ratio : M / Ω ≤ exp L ^ 23) :
    log (M / Ω) ∈ Set.Icc (20 * L) (23 * L) := by
  have h_lower : exp L ^ 20 ≤ M / Ω :=
    hM.trans (le_div_self ((by positivity : 0 ≤ exp L ^ 20).trans hM) hΩ (le_of_abs_le hΩ_upper))
  have h_pos : 0 < exp L ^ 20 := by positivity
  exact ⟨by simpa using log_le_log h_pos h_lower,
    by simpa using log_le_log (h_pos.trans_le h_lower) h_ratio⟩

/-- If `1 ≤ M rd / (2π) ≤ exp(L)^23`, then
`|log(M rd / (2π))| ≤ 23L`. -/
lemma abs_log_M_mul_rootDisc_le {M rd L : ℝ} (h_lower : 1 ≤ M * rd / (2 * π))
    (h_upper : M * rd / (2 * π) ≤ exp L ^ 23) :
    |log (M * rd / (2 * π))| ≤ 23 * L := by
  rw [abs_of_nonneg (log_nonneg h_lower)]
  simpa using log_le_log (one_pos.trans_le h_lower) h_upper

end Real

namespace ThetaLift

open Real

/-- For derivative order `y ≤ a ≤ exp(L)^2` and `log q ∈ [20L, 23L]`,
the logarithmic jet size `log(y!) + y log q` lies in `[20 y L, 25 y L]`. -/
lemma jetSize_mem_Icc {q L : ℝ} {y a : ℕ} (hya : y ≤ a)
    (ha : (a : ℝ) ≤ exp L ^ 2) (h_ratio : log q ∈ Set.Icc (20 * L) (23 * L)) :
    jetRowSize q y ∈ Set.Icc (20 * y * L) (25 * y * L) := by
  have h_fact : log y.factorial ≤ y * (2 * L) := by
    calc log y.factorial ≤ log ((exp L ^ 2) ^ y) := by
          gcongr
          grw [Nat.factorial_le_pow, Nat.cast_pow, hya, ha]
      _ = y * (2 * L) := by simp
  have h_lower : y * (20 * L) ≤ y * log q :=
    mul_le_mul_of_nonneg_left h_ratio.1 (Nat.cast_nonneg y)
  have h_upper : y * log q ≤ y * (23 * L) :=
    mul_le_mul_of_nonneg_left h_ratio.2 (Nat.cast_nonneg y)
  rw [jetRowSize]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

end ThetaLift
