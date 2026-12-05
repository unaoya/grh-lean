module

public import New.NumberTheory.DataExistence.DataScales

/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `New.Data`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `CyclotomicTower.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `New.eventually_exists_data_of_isAdmissibleData`: at every large `x` such data are the fields
  (`New.Data.HasFields`) of the data `New.Data`.
* `New.eventually_exists_data_with_common_place_ratio`: for large `x`, admissible data exist at every `x₁` in
  the logarithmic window, with a single place-count ratio independent of `x₁`.

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E = P.E s`, a group identified with `(ℤ/q₁)ˣ`;
  `P.placeOfInt s ν` is the place of the class of `ν`, and `P.placeClass` reduces this class modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.

## Relation to the literature

Known result: Behrend's construction for several equations at once. Source: Shapira, Behrend-type
constructions for sets of linear equations, Acta Arith. 2006 (after Behrend, PNAS 32, 1946); compare
Alon–Shapira, A characterization of easily testable induced subgraphs (2006), Lemma 4.1 (preprint
numbering). Form here: all weights up to a given bound are avoided at once, modulo an
integer, with a fixed number of digits and the explicit count of points on a sphere. This concerns
`behrendExponents_spec`.
-/

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s` and the field come from `x`. The places of weight `b` are
`-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The chosen `x₁` determines `b`.
The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The windows are those of `exists_prime_modEq_one_log_mem`, a consequence of the
Siegel–Walfisz theorem. That lemma needs an upper bound for the start of a window, so the upper
bound for `log N₋` is used as well.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters
namespace CyclotomicTower.Parameters.IsAdmissibleData
end CyclotomicTower.Parameters.IsAdmissibleData
namespace CyclotomicTower.Parameters.IsLargeScale
end CyclotomicTower.Parameters.IsLargeScale

@[expose] public section

namespace New

open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-! ### Admissible data -/

open CyclotomicTower.Parameters in
/-- The admissible data at the integers `x`, `x₁` and the real `W`. The ranks `m`, `r` and the
exponent `s` depend on `x`; the scale `b` depends on `x₁` and `W`; the set `T` of `b`-places (the
infinite places of `P.E s` that get the weight `b`), the
primes `p₀ = g 0`, `p₁ = g 1`, `N` and the elements `α`, `β` with `α ᾱ = p₀ p₁` and `β β̄ = N` are
any with the listed properties. -/
structure _root_.CyclotomicTower.Parameters.IsAdmissibleData (P : Parameters) (x x₁ : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- `m` is the least power of `2` with `m ≥ √x`. -/
  isLeast_m : IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} m
  /-- `r` is the least power of `3` with `r ≥ x⁵`. -/
  isLeast_r : IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} r
  /-- `s = 22 log₂ m`. -/
  two_pow_eq : 2 ^ s = m ^ 22
  /-- `b` is the least multiple of `q₁ x₁` that exceeds `exp (W ^ 6)`. -/
  isLeast_b : IsLeast {c : ℕ | P.q₁ s * x₁ ∣ c ∧ exp (W ^ 6) < c} b
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_eq_neg_one : ∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1
  /-- There are at least `towerDeg s / log b` of them. -/
  towerDeg_le : towerDeg s ≤ #T * log b
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse s ((r + 1 - m) * (5 * r)) T
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (g i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`. -/
  levelPrime_modEq_one (i : Fin 2) : g i ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : g.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (g i : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11)
  /-- The norm of `α` is `p₀ p₁`. -/
  α_mul_star : α * star α = g 0 * g 1
  /-- The level `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one : N ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, for the weights `b` on `T` and `x b / x₁` elsewhere. -/
  log_N_mem :
    let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / x₁
    log N ∈ Set.Icc (P.logLevelMin s m κ (g 0 * g 1) (log b))
      (P.logLevelMin s m κ (g 0 * g 1) (log b) + √(log b))
  /-- `β` times its complex conjugate is `N`. -/
  β_mul_star : β * star β = N

/-- The fields of the admissible data `D` are the given values, including the scale `x₁`. The arguments
are those of `Parameters.IsAdmissibleData`. The heterogeneous equality `≍` is used where the type of
a field depends on `D.towerExp`. -/
structure Data.HasFields {P : Parameters} (D : Data P) (x x₁ m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- The length of the prime sum is `x`. -/
  natX_eq : D.natX = x
  /-- The scale `D.natX₁` is `x₁`. -/
  natX₁_eq : D.natX₁ = x₁
  /-- The scale `D.natB` is `b`. -/
  natB_eq : D.natB = b
  /-- The rank `D.m` is `m`. -/
  m_eq : D.m = m
  /-- The rank `D.r` is `r`. -/
  r_eq : D.r = r
  /-- The exponent of the tower is `s`. -/
  towerExp_eq : D.towerExp = s
  /-- The set of `b`-places is `T`. -/
  bPlaces_heq : D.bPlaces ≍ T
  /-- The primes `p₀`, `p₁` are `g 0`, `g 1`. -/
  levelPrime_eq : D.levelPrime = g
  /-- The integer of `K` of norm `p₀ p₁` is `α`. -/
  piMBar_eq : D.piMBar = α
  /-- The level is `N`. -/
  N_eq : D.N = N
  /-- The integer of `E` whose product with its conjugate is the level is `β`. -/
  piN_heq : D.piN ≍ β

open CyclotomicTower.Parameters in
/-- `W` is a large scale for `y` with exponent `n`: `W` is small against `x = exp y` and large
against the parameters, `n` and the multiples of `y` and `y ^ n` listed below; `n` is so large that
`q₂² ≤ W ^ n` for `s ≤ 32 y` (`Parameters.q₂_sq_le`). -/
structure _root_.CyclotomicTower.Parameters.IsLargeScale (P : Parameters) (n : ℕ) (y W : ℝ) : Prop where
  /-- `(e W ^ 6) ^ 100 ≤ x`. -/
  log_W_le : 100 * (6 * log W + 1) ≤ y
  /-- `log W` is large against `P.constantBound`, a bound for the constants that depend on `q₀` and
  `d` only. -/
  const_le : 1e12 * P.constantBound ≤ log W
  /-- `W` is large against `y`. -/
  mul_y_le_W : 2e6 * y ≤ W
  /-- `W` is large against the class number of `K`. -/
  classNumber_le : 2 * classNumber P.K + 2 ≤ W
  /-- `n` is positive. -/
  n_pos : 0 < n
  /-- `n` is small against `W`. -/
  add_one_le : n + 1 ≤ W
  /-- `n log W` is large against `log q₂²`. -/
  le_mul_log_W : 99 * P.q₀ * P.d * y ≤ n * log W
  /-- Room for a set of Behrend's type. -/
  pow_le : ((sparsePlaceLogFactor 2 : ℕ) * y) ^ n ≤ W
  /-- The loss in the size of that set. -/
  mul_two_pow_le : (sparsePlaceLogFactor 3 : ℕ) * y * n * 2 ^ n ≤ W

open CyclotomicTower.Parameters in
/-- First positive integer strictly larger than the scale threshold. -/
noncomputable def _root_.CyclotomicTower.Parameters.largeScaleRank (P : Parameters) (ε : ℝ) : ℕ :=
  ⌊99 * (P.q₀ : ℝ) * P.d / (ε / 6)⌋₊ + 1

open CyclotomicTower.Parameters in
/-- For `0 < ε < 1 / 100` and `n = P.largeScaleRank ε`, the value `W = x ^ (ε / 6)` is a
large scale for `y = log x` with exponent `n` at every sufficiently large integer `x`. The scale
satisfies `0 < n`, `100 (6 log W + 1) ≤ y`,
`99 q₀ d y ≤ n log W`, and `W` is at least `2 · 10⁶ y`, `(5184 y) ^ n`, `7776 y n 2 ^ n`, `n + 1`,
`2 h + 2` with `h` the class number of `K = P.K`, and `exp (10¹² c)`, where `c = P.constantBound`
bounds the constants that depend on `q₀ = P.q₀` and `d = P.d` only. -/
lemma _root_.CyclotomicTower.Parameters.largeScaleRank_spec (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, P.IsLargeScale (P.largeScaleRank ε) (log x) ((x : ℝ) ^ (ε / 6)) := by
  have hε_six : 0 < ε / 6 := by positivity
  let n := P.largeScaleRank ε
  have hn_pos : 0 < n := Nat.zero_lt_succ _
  have hn : 99 * (P.q₀ : ℝ) * P.d < n * (ε / 6) :=
    (div_lt_iff₀ hε_six).1 (by
      simpa [n, largeScaleRank] using (Nat.lt_floor_add_one (99 * (P.q₀ : ℝ) * P.d / (ε / 6))))
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop hε_six).comp tendsto_natCast_atTop_atTop
  have h_pow_le (c : ℝ) (j : ℕ) : ∀ᶠ x : ℕ in atTop, c * log x ^ j ≤ (x : ℝ) ^ (ε / 6) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop j hε_six).const_mul_left c).eventuallyLE] with x hx
    simpa [abs_of_nonneg (rpow_nonneg x.cast_nonneg _)] using (le_norm_self _).trans hx
  filter_upwards [eventually_gt_atTop 0, h_pow_le 2e6 1, h_pow_le (((sparsePlaceLogFactor 2 : ℕ) : ℝ) ^ n) n,
    h_pow_le (((sparsePlaceLogFactor 3 : ℕ) : ℝ) * n * 2 ^ n) 1, hW.eventually_ge_atTop (exp (1e12 * P.constantBound)),
    hW.eventually_ge_atTop (2 * classNumber P.K + 2), hW.eventually_ge_atTop (n + 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (100 / (1 - 100 * ε))]
    with x hx h_large h_room h_count h_const h_classNumber hn_le
      (h_small : 100 / (1 - 100 * ε) ≤ log x)
  have h_log : log ((x : ℝ) ^ (ε / 6)) = ε / 6 * log x := log_rpow (mod_cast hx) _
  exact
    { log_W_le := by linarith only [h_log, (div_le_iff₀ (by linarith)).1 h_small]
      const_le := (le_log_iff_exp_le (by positivity)).2 h_const
      mul_y_le_W := by simpa only [pow_one] using h_large
      classNumber_le := h_classNumber, n_pos := hn_pos, add_one_le := hn_le
      le_mul_log_W := by grw [h_log, hn, mul_assoc]
      pow_le := by rwa [mul_pow]
      mul_two_pow_le := by linarith only [h_count] }

end New
namespace CyclotomicTower.Parameters
open New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField
namespace IsLargeScale

variable {P : Parameters} {n s : ℕ} {y W : ℝ}

/-- A large scale `W` (`Parameters.IsLargeScale`) is at least `1`. -/
lemma one_le (h_scale : P.IsLargeScale n y W) : 1 ≤ W := by
  linarith [h_scale.add_one_le, n.cast_nonneg (α := ℝ)]

/-- If `W` is a large scale for `y` (`Parameters.IsLargeScale`), then `100 ≤ y`. -/
lemma hundred_le (h_scale : P.IsLargeScale n y W) : 100 ≤ y := by
  linarith [h_scale.log_W_le, log_nonneg h_scale.one_le]

/-- At a large scale `W`, the modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` for `s ≤ 32 y`. -/
lemma q₂_sq_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n :=
  P.q₂_sq_le (by linarith [h_scale.hundred_le]) (one_pos.trans_le h_scale.one_le) hs
    h_scale.le_mul_log_W

/-- At a large scale `W`, `q₁ d ≤ W ^ n` for `s ≤ 32 y`, as `q₁ d` divides `q₂²`. -/
lemma q₁_mul_d_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) :
    (P.q₁ s * P.d : ℕ) ≤ W ^ n := by
  grw [Nat.le_of_dvd (NeZero.pos _) (P.q₁_mul_d_dvd_q₂.pow two_ne_zero), h_scale.q₂_sq_le hs]

/-- At a large scale `W`, `2 ^ s ≤ W ^ n` for `s ≤ 32 y`, as `2 ^ s` divides `q₁ d`. -/
lemma two_pow_le (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) : 2 ^ s ≤ W ^ n :=
  (h_scale.q₁_mul_d_le hs).trans' <| mod_cast Nat.le_of_dvd (mul_pos (NeZero.pos _) (Fact.out : P.d.Prime).pos)
    (((pow_dvd_pow 2 s.le_succ).trans P.two_pow_dvd_q₁).mul_right P.d)

/-- Let `W` be a large scale for `y` with exponent `n` under the parameters `P`
(`Parameters.IsLargeScale`). If `s ≤ 32 y` and `W ^ 6 ≤ L`, then `P.q₁ s * P.d ≤ exp L`. -/
lemma q₁_mul_d_le_exp (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y) {L : ℝ} (hL : W ^ 6 ≤ L) :
    (P.q₁ s * P.d : ℕ) ≤ exp L := by
  have hW : 0 ≤ W := zero_le_one.trans h_scale.one_le
  grw [h_scale.q₁_mul_d_le hs, ← hL,
    ← pow_mul_exp_le_exp_pow_six h_scale.one_le h_scale.add_one_le, ← one_le_exp hW, mul_one]

/-- Let the real `W` be a large scale for the real `y`, and let `s` be a natural number with
`s ≤ 32 y`. For `0 < x₁ ≤ exp W`, the least multiple `b` of `P.q₁ s * x₁` above `exp (W ^ 6)` is positive, in the
form `exp (log b) = b`; it has `log b` in `[W ^ 6, W ^ 6 + 1]` and `log log b` in
`[6 log W, 6 log W + 1]`. -/
lemma firstMultiple_log_log_bounds (h_scale : P.IsLargeScale n y W) (hs : s ≤ 32 * y)
    {x₁ : ℕ} (hx₁ : 0 < x₁) (hx₁_le : (x₁ : ℝ) ≤ exp W) :
    let b := firstMultipleAboveExp (P.q₁ s * x₁) (W ^ 6)
    IsLeast {c : ℕ | P.q₁ s * x₁ ∣ c ∧ exp (W ^ 6) < c} b ∧
      exp (log b) = b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hq₁_le : P.q₁ s ≤ W ^ n := by
    grw [Nat.le_mul_of_pos_right (P.q₁ s) (Fact.out : P.d.Prime).pos, h_scale.q₁_mul_d_le hs]
  obtain ⟨⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, h_log⟩ :=
    New.firstMultiple_log_log_bounds (NeZero.pos (P.q₁ s)) h_scale.one_le h_scale.add_one_le
      hq₁_le hx₁ hx₁_le
  exact ⟨⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, exp_log ((exp_pos (W ^ 6)).trans hb_lt), h_log⟩

end IsLargeScale
end CyclotomicTower.Parameters
namespace New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- Numerical bounds needed for the fields of the explicit datum in `IsAdmissibleData.toData`. -/
structure AdmissibleFieldBounds (P : Parameters) (x x₁ m r s b : ℕ) (W : ℝ) : Prop where
  exp_logX : exp (log x) = x
  exp_logX₁ : exp (log x₁) = x₁
  exp_logB : exp (log b) = b
  constantBound_le : 1e12 * P.constantBound ≤ log (log b)
  mul_log_logB_le_logX : 100 * log (log b) ≤ log x
  logX_le_logX₁ : 1e6 * log x ≤ log x₁
  logX₁_le_logB : 1e6 * log x₁ ≤ log b
  log_logX₁_le_log_logB : 6 * log (log x₁) ≤ log (log b)
  m_mem : (m : ℝ) ∈ Set.Icc (exp (log x / 2)) (2 * exp (log x / 2))
  r_mem : (r : ℝ) ∈ Set.Icc (exp (5 * log x)) (3 * exp (5 * log x))
  binaryRank_eq : m = binaryPowerAtLeastExpHalf (log x)
  ternaryRank_eq : r = ternaryPowerAtLeastExpFiveMul (log x)
  towerExponent_eq : s = reductionTowerExponent (log x)
  towerExp_le : s ≤ 32 * log x
  dvd_natB : P.q₁ s * x₁ ∣ b
  logB_mem : log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1)

open CyclotomicTower.Parameters CyclotomicTower.Parameters.IsAdmissibleData in
/-- Let `W` be a large scale for `log x`, and let admissible data at `x` and `W` be given. A term
`D : Data P` bundles such objects and scales `x`, `x₁` with the inequalities `(log b) ^ 100 ≤ x`,
`x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b`, `(log x₁) ^ 6 ≤ log b`, `10¹² P.constantBound ≤ log log b`,
`m ∈ [√x, 2 √x]` and `r ∈ [x⁵, 3 x⁵]`. There is a `D` whose fields equal the given objects, including the scale `x₁` (`Data.HasFields`). Moreover `W ^ 6 ≤ log b ≤ W ^ 6 + 1`. -/
lemma _root_.CyclotomicTower.Parameters.IsAdmissibleData.toData_bounds {P : Parameters} {x x₁ n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.K} {β : 𝓞 (P.E s)}
    (h_adm : P.IsAdmissibleData x x₁ W m r s b T g α N β)
    (h_scale : P.IsLargeScale n (log x) W)
    (hx₁_lower : 1e6 * log x ≤ log x₁) (hx₁_upper : log x₁ ≤ W) :
    AdmissibleFieldBounds P x x₁ m r s b W := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hy : 100 ≤ log x := h_scale.hundred_le
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  -- Use the rank bounds from `reductionRanks_spec` and the bound on `b` from
  -- `firstMultiple_log_log_bounds`.
  obtain ⟨hm, hr, hm_upper, hr_upper, hs⟩ := reductionRanks_spec (y := log x) (by linarith)
  have hm_eq : m = binaryPowerAtLeastExpHalf (log x) :=
    h_adm.isLeast_m.unique (by simpa [exp_half, exp_log hx_pos] using hm)
  have hr_eq : r = ternaryPowerAtLeastExpFiveMul (log x) :=
    h_adm.isLeast_r.unique (by simpa [exp_five_mul_log hx_pos] using hr)
  have hs_eq : s = reductionTowerExponent (log x) := Nat.pow_right_injective le_rfl <|
    show 2 ^ s = 2 ^ reductionTowerExponent (log x) by
      rw [h_adm.two_pow_eq, hm_eq, binaryPowerAtLeastExpHalf, reductionTowerExponent, pow_mul]
  rw [← hm_eq] at hm hm_upper
  rw [← hr_eq] at hr hr_upper
  rw [← hs_eq] at hs
  have hm := And.intro hm.1.2 hm_upper
  have hr := And.intro hr.1.2 hr_upper
  have hx₁_pos : (0 : ℝ) < x₁ := by linarith [log_le_self x₁.cast_nonneg]
  have hx₁_le : (x₁ : ℝ) ≤ exp W := (log_le_iff_le_exp hx₁_pos).1 hx₁_upper
  have h_scale_b := h_scale.firstMultiple_log_log_bounds hs (by exact_mod_cast hx₁_pos) hx₁_le
  dsimp only at h_scale_b
  have hb_eq_scale := h_adm.isLeast_b.unique h_scale_b.1
  rw [← hb_eq_scale] at h_scale_b
  obtain ⟨hb, hb_eq, h_log_b, h_log_log_lower, h_log_log_upper⟩ := h_scale_b
  obtain ⟨⟨hb_dvd : P.q₁ s * x₁ ∣ b, -⟩, -⟩ := hb
  have hb_large : 2e8 * W ≤ log b := by
    nlinarith only [pow_le_pow_right₀ hW_one (by norm_num : 2 ≤ 6), h_log_b.1, h_scale.mul_y_le_W,
      hy]
  have h_log_log : log (log x₁) ≤ log W :=
    log_le_log (by linarith) hx₁_upper
  exact ⟨exp_log hx_pos,
    exp_log hx₁_pos,
    hb_eq,
    by linarith [h_scale.const_le, log_nonneg hW_one],
    by linarith [h_scale.log_W_le],
    hx₁_lower,
    by linarith,
    by linarith,
    hm,
    hr,
    hm_eq,
    hr_eq,
    hs_eq,
    hs,
    hb_dvd,
    h_log_b⟩

open CyclotomicTower.Parameters CyclotomicTower.Parameters.IsAdmissibleData in
/-- The reduction data `D : Data P` with the given ranks, scales, levels, and defining integers. -/

noncomputable def _root_.CyclotomicTower.Parameters.IsAdmissibleData.toData {P : Parameters} {x x₁ n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.K} {β : 𝓞 (P.E s)}
    (h_adm : P.IsAdmissibleData x x₁ W m r s b T g α N β)
    (h_scale : P.IsLargeScale n (log x) W)
    (hx₁_lower : 1e6 * log x ≤ log x₁) (hx₁_upper : log x₁ ≤ W) : Data P :=
  let bounds := h_adm.toData_bounds h_scale hx₁_lower hx₁_upper
  { h_adm with
    m, r, towerExp := s, levelPrime := g, N
    natX := x, natX₁ := x₁, natB := b
    logX := log x, logX₁ := log x₁, logB := log b
    bPlaces := T, piMBar := α, piN := β
    levelPrime_prime := h_adm.levelPrime_prime
    levelPrime_modEq_one_q₂_sq := h_adm.levelPrime_modEq_one
    levelPrime_injective := h_adm.levelPrime_injective
    N_modEq_one_q₂_sq := h_adm.N_modEq_one
    weight τ := if τ ∈ T then b else x * b / x₁
    exp_logX := bounds.exp_logX
    exp_logX₁ := bounds.exp_logX₁
    exp_logB := bounds.exp_logB
    constantBound_le := bounds.constantBound_le
    mul_log_logB_le_logX := bounds.mul_log_logB_le_logX
    logX_le_logX₁ := bounds.logX_le_logX₁
    logX₁_le_logB := bounds.logX₁_le_logB
    log_logX₁_le_log_logB := bounds.log_logX₁_le_log_logB
    m_mem := bounds.m_mem, r_mem := bounds.r_mem
    binaryPowerIndex_spec := by
      rw [bounds.binaryRank_eq, bounds.towerExponent_eq]
      simp [binaryPowerAtLeastExpHalf, reductionTowerExponent, rankPowerIndex,
        Nat.log_pow (by decide : 1 < 2)]
    ternaryPowerIndex_spec := by
      rw [bounds.ternaryRank_eq]
      simp [ternaryPowerAtLeastExpFiveMul, rankPowerIndex, Nat.log_pow (by decide : 1 < 3)]
    towerExp_le := bounds.towerExp_le, dvd_natB := bounds.dvd_natB, weight_eq _ := rfl
    placeClass_of_mem_bPlaces := h_adm.placeClass_eq_neg_one
    towerDeg_le_card_bPlaces_mul := h_adm.towerDeg_le
    levelPrime_mem i := by simpa only [bounds.exp_logB] using h_adm.levelPrime_mem i
    piMBar_mul_star := h_adm.α_mul_star, piN_mul_star := h_adm.β_mul_star }

/-- For large `x` and `10⁶ log x ≤ log x₁ ≤ x^(ε/6)`, admissible data with scales `x, x₁`
are the fields of a `D : Data P` with `x^ε ≤ D.logB ≤ x^ε + 1`. -/
theorem eventually_exists_data_of_isAdmissibleData (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∀ (x₁ m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K)
      (N : ℕ) (β : 𝓞 (P.E s)), 1e6 * log x ≤ log x₁ → log x₁ ≤ (x : ℝ) ^ (ε / 6) →
      P.IsAdmissibleData x x₁ ((x : ℝ) ^ (ε / 6)) m r s b T g α N β →
      ∃ D : Data P, D.HasFields x x₁ m r s b T g α N β ∧ #D.bPlaces = #T ∧
        D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  filter_upwards [P.largeScaleRank_spec hε hε_lt] with x hx x₁ m r s b T g α N β hlo hhi h_adm
  let D := h_adm.toData hx hlo hhi
  have bounds := h_adm.toData_bounds hx hlo hhi
  have h_logB : D.logB = log b := rfl
  refine ⟨D, ⟨rfl, rfl, rfl, rfl, rfl, rfl, .rfl, rfl, rfl, rfl, .rfl⟩, rfl, ?_⟩
  simpa only [h_logB, rpow_div_six_pow_six] using bounds.logB_mem

open CyclotomicTower.Parameters CyclotomicTower.Parameters.IsLargeScale in
/-- Let `W` be a large scale for `y = log x` with exponent `n`. Let the windows `[U, U + W]` with
`W ≤ U ≤ W ^ (n + 7)` hold logarithms of primes `≡ 1` modulo the powers `(q₀ d) ^ k ≤ W ^ (n + 7)`,
`k > 1`. Then admissible data exist at `x` and `W`: the least powers `m ≥ √x` of `2` and `r ≥ x⁵` of
`3`; `s` with `2 ^ s = m ^ 22`; the least multiple `b > exp (W ^ 6)` of `P.q₁ s * x₁`; a sparse
set `T` of at least `towerDeg s / log b` infinite places of `E = P.E s` of class `-1` modulo `q₀`;
distinct primes `g 0`, `g 1` in `[b¹⁰, b¹¹]` and a prime `N` with `log N` in the interval of length
`√(log b)` that starts at `P.logLevelMin`, all `≡ 1` modulo `(q₀ d) ^ (2 (s + 6))`; and integers `α`
of `K = P.K = ℚ(√-d)` and `β` of `E` with `α ᾱ = g 0 * g 1` and `β β̄ = N`. -/
lemma _root_.CyclotomicTower.Parameters.IsLargeScale.exists_isAdmissibleData {P : Parameters} {x n : ℕ} {W : ℝ}
    (h_scale : P.IsLargeScale n (log x) W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (m r s : ℕ) (T : Finset (P.Φ s)), (towerDeg s : ℝ) ≤ #T * W ^ 6 ∧
      ∀ x₁ : ℕ, 1e6 * log x ≤ log x₁ → log x₁ ≤ W →
        ∃ (b : ℕ) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)),
          P.IsAdmissibleData x x₁ W m r s b T g α N β := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  -- Choose the ranks and tower exponent, and bound `m` by `W ^ n`.
  obtain ⟨hm, hr, -, hr_upper, hs⟩ :=
    reductionRanks_spec (y := log x) (by linarith)
  let m := binaryPowerAtLeastExpHalf (log x)
  let r := ternaryPowerAtLeastExpFiveMul (log x)
  let s := reductionTowerExponent (log x)
  let e := lowerPowerExponent 2 (exp (log x / 2))
  have hm_pow : m = 2 ^ (e + 1) := rfl
  have hs_eq : s = (e + 1) * 22 := rfl
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hs
  have hm_le : m ≤ W ^ n :=
    h_two_pow.trans' (mod_cast (Nat.le_self_pow (by norm_num) m).trans h_pow.ge)
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  -- Choose sparse places and bound their number before fixing the second scale.
  let T := P.sparsePlaces s n W
  obtain ⟨h_class_T, h_card, h_sparse⟩ := P.sparsePlaces_ranks_spec (by linarith) h_scale.n_pos
    hm_lower hr_upper h_pow hs hW_le h_two_pow (by linarith) h_scale.pow_le h_scale.mul_two_pow_le
  -- For each second scale, choose the digit bound and control the place weights.
  refine ⟨m, r, s, T, h_card, fun x₁ hx₁_lower hx₁_upper ↦ ?_⟩
  have hx₁_pos : (0 : ℝ) < x₁ := by linarith [log_le_self x₁.cast_nonneg]
  have hx₁_le : (x₁ : ℝ) ≤ exp W := (log_le_iff_le_exp hx₁_pos).1 hx₁_upper
  let b := firstMultipleAboveExp (P.q₁ s * x₁) (W ^ 6)
  obtain ⟨hb, hb_eq, hL, -⟩ : IsLeast _ b ∧ exp (log b) = b ∧ _ ∧ _ :=
    h_scale.firstMultiple_log_log_bounds hs (by exact_mod_cast hx₁_pos) hx₁_le
  set L : ℝ := log b
  have hL_sq : W ^ 2 ≤ L := (pow_le_pow_right₀ hW_one (by norm_num)).trans hL.1
  have hL_large : 2e8 * W ≤ L := by nlinarith only [hL_sq, h_large, hy]
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have hx_le : x ≤ x₁ := by
    exact_mod_cast (log_le_log_iff hx_pos hx₁_pos).1 (by linarith)
  have hb_ge : x₁ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / x₁
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) := by
    simpa [hb_eq] using ite_mul_div_mem_Icc (mod_cast hx_pos) hx_le hb_ge (τ ∈ T)
  -- Restrict the prime-window input to the needed modulus and starts in `[L, 24 m L]`.
  replace h_window (U : ℝ) (h_lower : L ≤ U) (h_upper : U ≤ 24 * m * L) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W) := by
    have h_top : 24 * L ≤ W ^ 7 := by
      nlinarith only [hL.2, one_le_pow₀ (n := 6) hW_one, h_large, hy]
    have h_modulus : (P.q₂ s ^ 2 : ℕ) ≤ W ^ (n + 7) :=
      (h_scale.q₂_sq_le hs).trans (pow_le_pow_right₀ hW_one (n.le_add_right 7))
    rw [Parameters.q₂, ← pow_mul] at h_modulus ⊢
    refine h_window _ (by omega) (mod_cast h_modulus) U ⟨by linarith, ?_⟩
    calc U ≤ m * (24 * L) := by linarith
      _ ≤ W ^ (n + 7) := by grw [hm_le, h_top, pow_add]
  -- Choose the prime pair and its norm element, then the level prime and its norm element.
  have h_classNumber_le : (2 * classNumber P.K + 2) * W ≤ L := by
    grw [h_scale.classNumber_le, ← sq, hL_sq]
  obtain ⟨p₀, p₁, α, h_ne, hp₀, hp₁, h_norm⟩ := P.exists_prime_pair_norm s hW_pos h_classNumber_le
    fun U hU ↦ h_window U (by linarith [hU.1]) (by linarith [hU.2])
  have hg : ∀ i : Fin 2, P.IsLevelPrimeInWindow s L (![p₀, p₁] i) :=
    Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
  have hm_two : 2 ≤ m := mod_cast (by linarith : (2 : ℝ) ≤ m)
  let L₀ := P.logLevelMin s m κ (p₀ * p₁) L
  let N := firstPrimeInLogWindow (P.q₂ s ^ 2) L₀ (L₀ + W)
  obtain ⟨hN, hN_mod, hN_log, hβ⟩ := P.levelPrimeInLogWindow_spec hm_two
    (by linarith) hL_sq hκ (hp₀.mul_mem_Icc hp₁) (h_scale.q₁_mul_d_le_exp hs hL.1)
    fun U hU ↦ h_window U (hm_mul.trans hU.1) hU.2
  exact ⟨b, ![p₀, p₁], α, N, P.primeNormElement s N,
    { isLeast_m := by simpa [exp_half, exp_log hx_pos] using hm
      isLeast_r := by simpa [exp_five_mul_log hx_pos] using hr
      two_pow_eq := h_pow, isLeast_b := hb
      placeClass_eq_neg_one := h_class_T, towerDeg_le := by grw [h_card, hL.1]
      sparse := h_sparse
      levelPrime_prime i := (hg i).prime, levelPrime_modEq_one i := (hg i).modEq_one
      levelPrime_injective := Matrix.injective_pair_iff_ne.2 h_ne
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      α_mul_star := h_norm
      N_prime := hN, N_modEq_one := hN_mod, log_N_mem := hN_log, β_mul_star := hβ }⟩

/-- For every large integer `x`, there is a ratio `c ∈ (0, x^ε]` such that each integer `x₁` with
`10⁶ log x ≤ log x₁ ≤ x^(ε/6)` gives data with `log b ≤ 2 x^ε`, `√x ≤ m` and
`#Φ_a / #Φ_b = c`. The ranks and sparse places determine `c` before `x₁` is chosen.
The former name `eventually_exists_data_at_natX₁` referred to the specified integer second scale. -/
theorem eventually_exists_data_with_common_place_ratio (P : Parameters) {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ c ∈ Set.Ioc (0 : ℝ) ((x : ℝ) ^ ε),
      ∀ x₁ : ℕ, 1e6 * log x ≤ log x₁ → log x₁ ≤ (x : ℝ) ^ (ε / 6) →
        ∃ D : Data P, D.natX = x ∧ D.natX₁ = x₁ ∧ D.logB ≤ 2 * (x : ℝ) ^ ε ∧
          √(x : ℝ) ≤ D.m ∧ (#D.aPlaces : ℝ) / #D.bPlaces = c := by
  let n := P.largeScaleRank ε
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [P.largeScaleRank_spec hε hε_lt,
    hW.eventually (exists_prime_modEq_one_log_mem _ (n + 7) h_four),
    eventually_exists_data_of_isAdmissibleData P hε hε_lt, eventually_ge_atTop 1]
    with x hx h_window h_data hx_one
  obtain ⟨m, r, s, T, h_card, h_exists⟩ := hx.exists_isAdmissibleData h_window
  have h_deg_pos : (0 : ℝ) < towerDeg s := Nat.cast_pos.2 <| by
    rw [towerDeg]
    exact Nat.mul_pos (pow_pos (by decide : 0 < (3 : ℕ)) _) (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hT_pos : (0 : ℝ) < #T := by
    by_contra! hT
    exact h_deg_pos.not_ge (h_card.trans (mul_nonpos_of_nonpos_of_nonneg hT (by positivity)))
  refine ⟨(towerDeg s : ℝ) / #T, ⟨div_pos h_deg_pos hT_pos, ?_⟩, fun x₁ hlo hhi ↦ ?_⟩
  · rw [div_le_iff₀ hT_pos, mul_comm, ← rpow_div_six_pow_six]
    exact h_card
  obtain ⟨b, g, α, N, β, h_adm⟩ := h_exists x₁ hlo hhi
  obtain ⟨D, h_fields, h_bPlaces, h_logB⟩ := h_data x₁ m r s b T g α N β hlo hhi h_adm
  have h_one : 1 ≤ (x : ℝ) ^ ε := one_le_rpow (by exact_mod_cast hx_one) hε.le
  refine ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, by linarith [h_logB.2], ?_, ?_⟩
  · rw [h_fields.m_eq]
    exact h_adm.isLeast_m.1.2
  · have h_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
      Parameters.card_placeClass_eq_one_eq_towerDeg (P := P)
        (P.q₀.dvd_mul_right (towerDeg D.towerExp))
    rw [h_aPlaces, h_bPlaces, h_fields.towerExp_eq]

end New
