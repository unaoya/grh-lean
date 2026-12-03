module

public import New.NumberTheory.DataExistence.BehrendPlaces
public import New.NumberTheory.DataExistence.PrimeWindowNorms

/-!
# Ranks, scales and level bounds for admissible data

The ranks are least powers of two and three. Their estimates give bounds on
the tower exponent, the sparse set of places, and the prime in the window for
the principal level. The divisibility condition on the weight scale is
implemented by the first multiple above the prescribed exponential.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters

@[expose] public section

namespace New

open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- Exponent just below the first power of `q` reaching `z`, computed by the ceiling
logarithm of the integer ceiling. -/
noncomputable def lowerPowerExponent (q : ℕ) (z : ℝ) : ℕ := (Nat.clog q ⌈z⌉₊).pred

/-- The next power is the least power reaching the threshold, while the preceding power is below
it. -/
lemma lowerPowerExponent_spec {q : ℕ} {z : ℝ} (hq : 1 < q) (hz : 1 < z) :
    let e := lowerPowerExponent q z
    IsLeast {n : ℕ | (∃ j : ℕ, n = q ^ j) ∧ z ≤ n} (q ^ (e + 1)) ∧ (q : ℝ) ^ e < z := by
  have hceil : 1 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
  have hsucc : lowerPowerExponent q z + 1 = Nat.clog q ⌈z⌉₊ :=
    Nat.succ_pred_eq_of_pos (Nat.clog_pos hq hceil)
  refine ⟨⟨⟨⟨_, rfl⟩, Nat.ceil_le.mp (by rw [hsucc]; exact Nat.le_pow_clog hq _)⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨j, rfl⟩, hj⟩
    rw [hsucc]
    exact Nat.pow_le_pow_right hq.le ((Nat.clog_le_iff_le_pow hq).2 (Nat.ceil_le.mpr hj))
  · exact_mod_cast Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self hq hceil)

/-- A power of `2` at least `exp (y / 2)`, the least such power for `2 ≤ y`.
The former name `reductionBinaryRank` referred to its use as the binary rank of admissible data. -/
noncomputable def binaryPowerAtLeastExpHalf (y : ℝ) : ℕ :=
  2 ^ (lowerPowerExponent 2 (exp (y / 2)) + 1)

/-- A power of `3` at least `exp (5 * y)`, the least such power for `2 ≤ y`.
The former name `reductionTernaryRank` referred to its use as the ternary rank of admissible
data. -/
noncomputable def ternaryPowerAtLeastExpFiveMul (y : ℝ) : ℕ :=
  3 ^ (lowerPowerExponent 3 (exp (5 * y)) + 1)

/-- The tower exponent, which is `22` times the exponent in `binaryPowerAtLeastExpHalf y`. -/
noncomputable def reductionTowerExponent (y : ℝ) : ℕ :=
  (lowerPowerExponent 2 (exp (y / 2)) + 1) * 22

/-- For `y ≥ 2`, the binary and ternary ranks are the least powers above their thresholds and
are at most `2 * exp (y / 2)` and `3 * exp (5 * y)`, respectively. The tower exponent is at
most `32 * y`. -/
lemma reductionRanks_spec {y : ℝ} (hy : 2 ≤ y) :
    IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ exp (y / 2) ≤ n} (binaryPowerAtLeastExpHalf y) ∧
    IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ exp (5 * y) ≤ n} (ternaryPowerAtLeastExpFiveMul y) ∧
    binaryPowerAtLeastExpHalf y ≤ 2 * exp (y / 2) ∧
    ternaryPowerAtLeastExpFiveMul y ≤ 3 * exp (5 * y) ∧ reductionTowerExponent y ≤ 32 * y := by
  let a := lowerPowerExponent 2 (exp (y / 2))
  let c := lowerPowerExponent 3 (exp (5 * y))
  obtain ⟨hm, hm_pred_lt : ((2 : ℕ) : ℝ) ^ a < exp (y / 2)⟩ :=
    lowerPowerExponent_spec (z := exp (y / 2)) one_lt_two (Real.one_lt_exp_iff.mpr (by linarith))
  obtain ⟨hr, hr_pred_lt : ((3 : ℕ) : ℝ) ^ c < exp (5 * y)⟩ :=
    lowerPowerExponent_spec (q := 3) (z := exp (5 * y)) (by simp) (Real.one_lt_exp_iff.mpr (by linarith))
  refine ⟨hm, hr, by simpa [binaryPowerAtLeastExpHalf, a, pow_succ'] using hm_pred_lt.le,
    by simpa [ternaryPowerAtLeastExpFiveMul, c, pow_succ'] using hr_pred_lt.le, ?_⟩
  change ((a + 1) * 22 : ℕ) ≤ (32 : ℝ) * y
  -- `a log 2 < y / 2` and `2 ≤ y`
  rw [← log_lt_iff_lt_exp (by positivity), log_pow, Nat.cast_ofNat] at hm_pred_lt
  push_cast
  nlinarith [log_two_gt_d9]

/-- The coefficient `multiple * 81 * 32` in the bounds for sparse places. For `y = log x`,
the bounds `l₀ s ≤ 81 * s` and `s ≤ 32 * y` together give `l₀ s ≤ 81 * 32 * y`. -/
abbrev sparsePlaceLogFactor (multiple : ℕ) : ℕ := multiple * 81 * 32

/-- The inequality `2 l₀ (k t + 1) < 2 ^ s` for `k = r + 1 - m`, `t = 5 r` and
`l₀ = 3 ^ (⌊log₃ s⌋ + 4)`, the bound on the exponents in `Parameters.IsSparse`. It holds when
`0 < y`, `10⁶ y ≤ exp y`, `exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`, `2 ^ s = m ^ 22` and
`l₀ ≤ 2592 y`. -/
lemma mul_rank_lt_two_pow {y : ℝ} {m r s : ℕ} (hy : 0 < y) (h_large : 1e6 * y ≤ exp y)
    (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hl : l₀ s ≤ (sparsePlaceLogFactor 1 : ℕ) * y) : 2 * l₀ s * ((r + 1 - m) * (5 * r) + 1) < 2 ^ s := by
  have h_rank : (((r + 1 - m) * (5 * r) + 1 : ℕ) : ℝ) ≤ 46 * exp (5 * y) ^ 2 := by
    have hm_pos : 0 < m := mod_cast (exp_pos _).trans_le hm
    grw [show r + 1 - m ≤ r by omega]
    push_cast
    grw [hr, hr]
    linarith [one_le_pow₀ (n := 2) (one_le_exp (x := 5 * y) (by positivity))]
  rw [h_pow, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc _ ≤ 2 * ((sparsePlaceLogFactor 1 : ℕ) * y) * (46 * exp (5 * y) ^ 2) := by grw [h_rank, hl, Nat.cast_ofNat]
    _ < 1e6 * y * exp (5 * y) ^ 2 := by nlinarith [mul_pos hy (pow_pos (exp_pos (5 * y)) 2)]
    _ ≤ exp y * exp (5 * y) ^ 2 := by gcongr
    _ = exp (y / 2) ^ 22 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      ring_nf
    _ ≤ m ^ 22 := by gcongr

open CyclotomicTower.Parameters in
/-- The modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` if `2 ≤ y`, `0 < W`, `s ≤ 32 y` and
`99 q₀ d y ≤ n log W`. -/
lemma _root_.CyclotomicTower.Parameters.q₂_sq_le (P : Parameters) {s n : ℕ} {y W : ℝ} (hy : 2 ≤ y) (hW : 0 < W)
    (hs : s ≤ 32 * y) (hn : 99 * P.q₀ * P.d * y ≤ n * log W) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n := by
  have h_prod : (0 : ℝ) ≤ P.q₀ * P.d := by positivity
  rw [Parameters.q₂, ← pow_mul, Nat.cast_pow, Nat.cast_mul]
  refine pow_le_of_le_log hW ?_
  grw [log_pow, ← hn, log_le_self h_prod]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hs h_prod, mul_le_mul_of_nonneg_right hy h_prod]

/-- For `0 ≤ W`, the logarithm of the integer `⌊exp W⌋` lies in `[W - 1, W]`. -/
lemma log_floor_exp_mem_Icc {W : ℝ} (hW : 0 ≤ W) : log ⌊exp W⌋₊ ∈ Set.Icc (W - 1) W := by
  have h_one : (1 : ℝ) ≤ ⌊exp W⌋₊ := mod_cast Nat.floor_pos.2 (one_le_exp hW)
  rw [Set.mem_Icc, le_log_iff_exp_le (by linarith), log_le_iff_le_exp (by linarith), exp_sub,
    div_le_iff₀ (exp_pos 1)]
  -- `exp W ≤ ⌊exp W⌋ e`, since `exp W < ⌊exp W⌋ + 1 ≤ 2 ⌊exp W⌋` and `2 ≤ e`
  exact ⟨by nlinarith [Nat.lt_floor_add_one (exp W), add_one_le_exp 1], Nat.floor_le (exp_pos W).le⟩

/-- The first multiple of `q` strictly above `exp U` for `0 < q`. -/
noncomputable def firstMultipleAboveExp (q : ℕ) (U : ℝ) : ℕ := q * (⌊exp U / q⌋₊ + 1)

/-- The least multiple of `q` that exceeds `exp U` has logarithm in `[U, U + 1]` if `q ≤ exp U`. -/
lemma firstMultipleAboveExp_spec {q : ℕ} {U : ℝ} (hq : 0 < q) (h_le : q ≤ exp U) :
    let b := firstMultipleAboveExp q U
    IsLeast {b : ℕ | q ∣ b ∧ exp U < b} b ∧ log b ∈ Set.Icc U (U + 1) := by
  dsimp only [firstMultipleAboveExp]
  have hq' : (0 : ℝ) < q := mod_cast hq
  have h_lt_iff (c : ℕ) : exp U < (q * c : ℕ) ↔ ⌊exp U / q⌋₊ < c := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀' hq', Nat.cast_mul]
  have h_lt : exp U < (q * (⌊exp U / q⌋₊ + 1) : ℕ) := (h_lt_iff _).2 (Nat.lt_succ_self _)
  refine ⟨⟨⟨dvd_mul_right .., h_lt⟩, ?_⟩, (le_log_iff_exp_le (by positivity)).2 h_lt.le, ?_⟩
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact Nat.mul_le_mul_left q ((h_lt_iff c).1 hc)
  · have h_floor : q * ⌊exp U / q⌋₊ ≤ exp U := (le_div_iff₀' hq').1 (Nat.floor_le (by positivity))
    rw [log_le_iff_le_exp (by positivity), exp_add, Nat.cast_mul, Nat.cast_succ]
    nlinarith [add_one_le_exp 1, exp_pos U]

/-- `W ^ n exp W ≤ exp (W ^ 6)` if `1 ≤ W` and `n + 1 ≤ W`. -/
lemma pow_mul_exp_le_exp_pow_six {n : ℕ} {W : ℝ} (hW : 1 ≤ W) (hn : n + 1 ≤ W) :
    W ^ n * exp W ≤ exp (W ^ 6) :=
  calc W ^ n * exp W ≤ exp W ^ n * exp W := by
        gcongr
        linarith [add_one_le_exp W]
    _ = exp ((n + 1) * W) := by rw [← exp_nat_mul, ← exp_add, add_one_mul]
    _ ≤ exp (W ^ 6) := by grw [hn, ← sq, pow_le_pow_right₀ hW (by norm_num : 2 ≤ 6)]

/-- The scale `b`, the least multiple of `q x₁` above `exp (W ^ 6)`, where `x₁ = ⌊exp W⌋` and
`q ≤ W ^ n`: `log b` lies in `[W ^ 6, W ^ 6 + 1]`, and `log log b` in `[6 log W, 6 log W + 1]`. -/
lemma firstMultiple_log_log_bounds {q n : ℕ} {W : ℝ} (hq : 0 < q) (hW : 1 ≤ W)
    (hn : n + 1 ≤ W) (hq_le : q ≤ W ^ n) :
    let b := firstMultipleAboveExp (q * ⌊exp W⌋₊) (W ^ 6)
    IsLeast {b : ℕ | q * ⌊exp W⌋₊ ∣ b ∧ exp (W ^ 6) < b} b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hW_pow : 1 ≤ W ^ 6 := one_le_pow₀ hW
  have h_step_le : (q * ⌊exp W⌋₊ : ℕ) ≤ exp (W ^ 6) := by
    grw [← pow_mul_exp_le_exp_pow_six hW hn, Nat.cast_mul, hq_le, Nat.floor_le (exp_pos W).le]
  obtain ⟨hb, h_lower, h_upper⟩ := firstMultipleAboveExp_spec
    (mul_pos hq (Nat.floor_pos.2 (one_le_exp (by linarith)))) h_step_le
  have h_log_pow : log (W ^ 6) = 6 * log W := by simp
  refine ⟨hb, ⟨h_lower, h_upper⟩, h_log_pow.ge.trans (log_le_log (by linarith) h_lower), ?_⟩
  rw [← h_log_pow, log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
  nlinarith [add_one_le_exp 1]

open CyclotomicTower.Parameters in
/-- Let `2 ≤ y`, `0 < n`, `10⁶ y ≤ W ≤ exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`,
`2 ^ s = m ^ 22 ≤ W ^ n`, `s ≤ 32 y`, `(5184 y) ^ n ≤ W` and `7776 y n 2 ^ n ≤ W`. At least
`towerDeg s / W ^ 6` places of class `-1` modulo `q₀` form a set that is sparse for the primes
`ℓ ≤ k t`, where `k = r + 1 - m` and `t = 5 r`: it has no places `σ, τ, ρ` with `τ / σ ≡ ± ℓ ^ i`
and `ρ / σ ≡ ± ℓ ^ j`, `0 < i < j < l₀`, modulo the part of `q₁` prime to `ℓ`
(`Parameters.IsSparse`). -/
lemma _root_.CyclotomicTower.Parameters.sparsePlaces_ranks_spec (P : Parameters) {m r s n : ℕ} {y W : ℝ} (hy : 2 ≤ y)
    (hn : 0 < n) (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hs : s ≤ 32 * y) (hW : W ≤ exp (y / 2)) (h_upper : 2 ^ s ≤ W ^ n) (h_large : 1e6 * y ≤ W)
    (h_room : ((sparsePlaceLogFactor 2 : ℕ) * y) ^ n ≤ W)
    (h_count : (sparsePlaceLogFactor 3 : ℕ) * y * n * 2 ^ n ≤ W) :
    let T := P.sparsePlaces s n W
    (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s ((r + 1 - m) * (5 * r)) T := by
  have hW_one : 1 < W := by linarith
  have h_lower : W ≤ 2 ^ s :=
    calc W ≤ m ^ 22 := (hW.trans hm).trans (le_self_pow₀ (by linarith) (by norm_num))
      _ = 2 ^ s := mod_cast h_pow.symm
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h, hW_one.not_ge] at h_lower
  have hl : l₀ s ≤ (sparsePlaceLogFactor 1 : ℕ) * y := by
    norm_num [sparsePlaceLogFactor]
    linarith [show (l₀ s : ℝ) ≤ 81 * s from mod_cast l₀_le_mul hs_ne]
  have h_exp : 1e6 * y ≤ exp y := (h_large.trans hW).trans (exp_le_exp.2 (by linarith))
  refine P.sparsePlaces_spec hn hW_one.le h_lower h_upper ?_ ?_
    (mul_rank_lt_two_pow (by linarith) h_exp hm hr h_pow hl)
  · grw [← h_room, hl, ← mul_assoc, show (2 : ℝ) * (sparsePlaceLogFactor 1 : ℕ) = (sparsePlaceLogFactor 2 : ℕ) by
      norm_num [sparsePlaceLogFactor]]
  · grw [hl, ← le_self_pow₀ hW_one.le three_ne_zero]
    norm_num [sparsePlaceLogFactor] at h_count ⊢
    linarith

open CyclotomicTower.Parameters in
/-- The level `N`. Let `E = P.E s = K(ζ_{q₁})` with `K = ℚ(√-d)`, `d = P.d` and `q₁ = P.q₁ s`. Let
`b = exp L` with `7 ≤ L` and `W ^ 2 ≤ L`, let `2 ≤ m`, let the weights `κ τ` at the infinite places
`τ` of `E` lie in `[1, b]` and `M` in `[b ^ 20, b ^ 22]`, and let `q₁ d ≤ b`. Let each window
`[U, U + W]` with `m L ≤ U ≤ 24 m L` hold the logarithm of a prime `≡ 1` modulo `q₂²`. There is such
a prime `N` with `log N₋ ≤ log N ≤ log N₋ + √L` and `N = y ȳ` for the explicit integer
`primeNormElement`. -/
lemma _root_.CyclotomicTower.Parameters.levelPrimeInLogWindow_spec (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ}
    {W L : ℝ} (hm_two : 2 ≤ m) (hL_seven : 7 ≤ L) (hW_sq : W ^ 2 ≤ L)
    (hκ_mem : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Set.Icc 1 (exp L))
    (hM_mem : (M : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22)) (h_cond : (P.q₁ s * P.d : ℕ) ≤ exp L)
    (h_window : ∀ U ∈ Set.Icc (m * L) (24 * m * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W)) :
    let L₀ := P.logLevelMin s m κ M L
    let N := firstPrimeInLogWindow (P.q₂ s ^ 2) L₀ (L₀ + W)
    N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧
      log N ∈ Set.Icc (P.logLevelMin s m κ M L) (P.logLevelMin s m κ M L + √L) ∧
      P.primeNormElement s N * star (P.primeNormElement s N) = N := by
  let L₀ := P.logLevelMin s m κ M L
  let N := firstPrimeInLogWindow (P.q₂ s ^ 2) L₀ (L₀ + W)
  obtain ⟨hN, h_mod, h_lower, h_upper⟩ := firstPrimeInLogWindow_spec
    (h_window L₀ (P.logLevelMin_mem_Icc hm_two hL_seven hκ_mem hM_mem h_cond))
  have h_four : 4 ∣ P.q₂ s ^ 2 :=
    calc 4 ∣ P.q₀ := .trans (by norm_num) P.dvd_q₀
      _ ∣ P.q₁ s * P.d := (dvd_mul_right P.q₀ (towerDeg s)).mul_right P.d
      _ ∣ P.q₂ s ^ 2 := P.q₁_mul_d_dvd_q₂.pow two_ne_zero
  have hy := P.primeNormElement_spec s hN (h_mod.of_dvd h_four)
  exact ⟨hN, h_mod, ⟨h_lower, by grw [h_upper, le_sqrt_of_sq_le hW_sq]⟩, hy⟩

/-- For any proposition `p`, the value `if p then b else x * b / x₁` (natural-number division) lies
in `[1, b]` if `1 ≤ x ≤ x₁ ≤ b`. -/
lemma ite_mul_div_mem_Icc {x x₁ b : ℕ} (hx : 1 ≤ x) (hx₁ : x ≤ x₁) (hb : x₁ ≤ b) (p : Prop)
    [Decidable p] : (if p then b else x * b / x₁) ∈ Set.Icc 1 b := by
  split_ifs
  exacts [⟨by omega, le_rfl⟩, ⟨Nat.div_pos (hb.trans (Nat.le_mul_of_pos_left b hx)) (by omega),
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right b hx₁)⟩]

lemma exp_five_mul_log {x : ℝ} (hx : 0 < x) : exp (5 * log x) = x ^ 5 := by
  simpa [exp_log hx] using exp_nat_mul (log x) 5

lemma rpow_div_six_pow_six (x : ℕ) (ε : ℝ) : ((x : ℝ) ^ (ε / 6)) ^ 6 = (x : ℝ) ^ ε := by
  simp [← rpow_mul_natCast x.cast_nonneg]

end New
