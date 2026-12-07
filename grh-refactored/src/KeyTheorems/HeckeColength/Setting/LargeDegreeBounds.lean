module

public import KeyTheorems.HeckeColength.Setting.TwistingData
public import KeyTheorems.HeckeColength.Setting.MeanDepthBound

/-!
# The degree conditions for the elementary divisor bound

Size estimates compare the allowed defect and the precision with the dimension and the degree.

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section



noncomputable section

namespace HeckeColength

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

/-- A bound for the middle multinomial exponent gives a bound for its contribution to
the mean elementary-divisor exponent. -/
lemma mul_le_divisorConstant_of_mul_pow_le {N P k n r : ℕ} {c : ℝ}
    (hP : 0 < P) (hc : c * (P : ℝ) ^ (2 * r) ≤ n) :
    N * c ≤ divisorConstant N P k n r := by
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have h_div : c ≤ n / (P : ℝ) ^ (2 * r) := (le_div_iff₀ (by positivity)).2 hc
  calc N * c ≤ N * (n / (P : ℝ) ^ (2 * r)) := by gcongr
    _ = N * n * (1 / (P : ℝ) ^ (2 * r)) := by ring
    _ ≤ divisorConstant N P k n r := by
      unfold divisorConstant
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- A degree bound in terms of the residue-field size bounds the multinomial exponent times
the inverse squared depth scale. -/
lemma multinomialExponent_mul_pow_le_of_degree_bound {p e N k n r : ℕ}
    (hp : 2 ≤ p) (hP : 5 ≤ p ^ e) (hN : 2 ≤ N) (hk : 2 ≤ k)
    (hn : (N * k * Real.log ((p ^ e) ^ N : ℕ)) ^ 5 * ((p ^ e : ℕ) : ℝ) ^ (3 * r) ≤ n) :
    ((k ^ 2 * (e * N) : ℕ) : ℝ) * ((p ^ e : ℕ) : ℝ) ^ (2 * r) ≤ n := by
  set L : ℝ := Real.log ((p ^ e) ^ N : ℕ)
  have hq : (5 : ℝ) ≤ ((p ^ e) ^ N : ℕ) := by
    exact_mod_cast hP.trans (Nat.le_self_pow (by omega) (p ^ e))
  have hL : 1 ≤ L :=
    (Real.le_log_iff_exp_le ((by norm_num : (0 : ℝ) < 5).trans_le hq)).2
      (Real.exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 5).trans hq))
  have hP' : (1 : ℝ) ≤ (p ^ e : ℕ) := by
    exact_mod_cast (by omega : 1 ≤ p ^ e)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h_log_p : Real.log 2 ≤ Real.log p :=
    Real.log_le_log two_pos (by exact_mod_cast hp)
  have h_log_q : L = e * N * Real.log p := by
    dsimp only [L]
    rw [← pow_mul, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  have h_eN : (e * N : ℝ) ≤ 3 / 2 * L := by
    nlinarith [Real.log_two_gt_d9, show (0 : ℝ) ≤ e * N by positivity]
  have h_one_le : 1 ≤ N * k * L :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) hL
  have h_const : (3 / 2 : ℝ) ≤ N * (N * L) :=
    (by linarith : (3 / 2 : ℝ) ≤ N).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) hL))
  have h_multinomial : ((k ^ 2 * (e * N) : ℕ) : ℝ) ≤ 3 / 2 * k ^ 2 * L := by
    push_cast
    calc (k : ℝ) ^ 2 * (e * N) ≤ k ^ 2 * (3 / 2 * L) := by gcongr
      _ = _ := by ring
  calc ((k ^ 2 * (e * N) : ℕ) : ℝ) * ((p ^ e : ℕ) : ℝ) ^ (2 * r)
      ≤ 3 / 2 * k ^ 2 * L * ((p ^ e : ℕ) : ℝ) ^ (2 * r) := by gcongr
    _ ≤ N * (N * L) * k ^ 2 * L * ((p ^ e : ℕ) : ℝ) ^ (2 * r) := by gcongr
    _ = (N * k * L) ^ 2 * ((p ^ e : ℕ) : ℝ) ^ (2 * r) := by ring
    _ ≤ (N * k * L) ^ 5 * ((p ^ e : ℕ) : ℝ) ^ (3 * r) := by gcongr <;> norm_num
    _ ≤ n := hn

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O) [IsDomain O] [ValuationRing O] [CharZero O]

/-! ### The standing assumptions and the sizes that follow -/

section Sizes

omit [IsDomain O] [ValuationRing O] [CharZero O]

/-- The size conditions in the theorem on elementary divisors, for the rank `k`, the degree `n`,
the size `r` of the first block and the proportion `θ` of exceptional elementary divisors. -/
structure IsLargeDegree (k n r : ℕ) (θ : ℝ) : Prop where
  /-- The first block is not empty. -/
  block_pos : 0 < r
  /-- The first block is at most half of the rank. -/
  two_mul_block_le : 2 * r ≤ k
  /-- The proportion `θ` is positive. -/
  proportion_pos : 0 < θ
  /-- The proportion `θ` is at most `1`. -/
  proportion_le_one : θ ≤ 1
  /-- The residue field is large against the degree. -/
  degree_pow_le : n ^ 4 ≤ T.q
  /-- The degree is large against `N k log q / θ` and `P ^ r`. -/
  le_degree : (N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) ≤ n

/-- The precision `c = 5 N c₀`, with `c₀ = T.multinomialExponent k`, of the congruences modulo
`w ^ c` that are imposed on the value of a function at an edge. -/
def congruencePrecision (k : ℕ) : ℕ := 5 * (N * T.multinomialExponent k)

omit [NeZero N] in
lemma congruencePrecision_le_mul_log (k : ℕ) :
    (T.congruencePrecision k : ℝ) ≤ 15 / 2 * k ^ 2 * N * Real.log T.q := by
  grw [congruencePrecision, Nat.cast_mul, Nat.cast_mul, T.multinomialExponent_le_mul_log k]
  exact le_of_eq (by ring)

namespace IsLargeDegree

variable {T : FrobeniusCycle N W O} {r : ℕ} {θ : ℝ}

omit [NeZero N] in
/-- Large degree (`HeckeColength.FrobeniusCycle.IsLargeDegree`) forces the rank `k ≥ 2 r` to be at least
`2`. -/
lemma two_le_rank (h_large : T.IsLargeDegree k n r θ) : 2 ≤ k := by
  linarith [h_large.block_pos, h_large.two_mul_block_le]

lemma four_le_mul (h_large : T.IsLargeDegree k n r θ) : 4 ≤ N * k :=
  Nat.mul_le_mul T.two_le_card_letters h_large.two_le_rank

omit [NeZero N] in
/-- Dividing `N k log q` by the proportion `θ ∈ (0, 1]` of exceptional elementary divisors does not
make it smaller; here `q = P ^ N` is the size of the residue field. -/
lemma mul_log_le_div (h_large : T.IsLargeDegree k n r θ) :
    N * k * Real.log T.q ≤ N * k * Real.log T.q / θ :=
  le_div_self (by positivity) h_large.proportion_pos h_large.proportion_le_one

/-- Let `T` be a Frobenius cycle: a prime `p`, a power `P = T.P` of `p` and `N` ring maps `W → O`
(the letters), each the `P`-th power of the one before modulo `p`, where the residue field of `W`
has `q = P ^ N` elements. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `(N k) ^ 5 ≤ n`, because `log q ≥ 1`. -/
lemma mul_pow_le_degree (h_large : T.IsLargeDegree k n r θ) : (N * k) ^ 5 ≤ n := by
  have h_log : 1 ≤ Real.log T.q := by
    have h_five : (5 : ℝ) ≤ T.q := mod_cast T.five_le_P.trans (Nat.le_self_pow (NeZero.ne N) T.P)
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have hθ : 0 < θ := h_large.proportion_pos
  have h_base : (N * k : ℝ) ≤ N * k * Real.log T.q / θ :=
    (le_mul_of_one_le_right (by positivity) h_log).trans h_large.mul_log_le_div
  rify
  calc ((N : ℝ) * k) ^ 5 ≤ (N * k * Real.log T.q / θ) ^ 5 := by gcongr
    _ ≤ (N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ T.one_lt_P.le)
    _ ≤ n := h_large.le_degree

/-- Under the size conditions `h_large`, `27 ≤ log T.q`: from `T.q ≥ n ^ 4` and
`n ≥ (N k) ^ 5 ≥ 4 ^ 5` follows `log T.q ≥ 40 log 2 ≥ 27`. -/
lemma twenty_seven_le_log_q (h_large : T.IsLargeDegree k n r θ) : 27 ≤ Real.log T.q := by
  have h_two : 2 ^ 40 ≤ T.q :=
    calc 2 ^ 40 = (4 ^ 5) ^ 4 := by norm_num
      _ ≤ ((N * k) ^ 5) ^ 4 := by grw [← h_large.four_le_mul]
      _ ≤ T.q := (Nat.pow_le_pow_left h_large.mul_pow_le_degree 4).trans h_large.degree_pow_le
  calc (27 : ℝ) ≤ 40 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log (2 ^ 40) := by simp
    _ ≤ Real.log T.q := Real.log_le_log (by positivity) (mod_cast h_two)

/-- Let `T` be a Frobenius cycle: a prime `p`, a power `P = T.P` of `p` and `N` ring maps `W → O`
(the letters), each the `P`-th power of the one before modulo `p`, where the residue field of `W`
has `q = P ^ N` elements. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. For `2 ℓ = N` one has `N k (ℓ + 2) n + n + k < P ^ ℓ`, because
`P ^ ℓ = √q ≥ n ^ 2` and `n ≥ (N k) ^ 2 + 2`. -/
lemma mul_degree_add_lt_P_pow (h_large : T.IsLargeDegree k n r θ) {ℓ : ℕ} (hℓ : ℓ + ℓ = N) :
    N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ := by
  have hN : 2 ≤ N := T.two_le_card_letters
  have hk : 2 ≤ k := h_large.two_le_rank
  have h_sqrt : n ^ 2 ≤ T.P ^ ℓ := by
    rw [← Nat.pow_le_pow_iff_left two_ne_zero, ← pow_mul, ← pow_mul, mul_two ℓ, hℓ]
    exact h_large.degree_pow_le
  have hℓ_le : ℓ + 2 ≤ N * k := by nlinarith
  have h_sq : (N * k) ^ 2 + 2 ≤ n :=
    calc (N * k) ^ 2 + 2 ≤ (N * k) ^ 2 * 4 ^ 3 := by nlinarith
      _ ≤ (N * k) ^ 2 * (N * k) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_large.four_le_mul 3)
      _ = (N * k) ^ 5 := by ring
      _ ≤ n := h_large.mul_pow_le_degree
  have hk_lt : k < n := by nlinarith
  calc N * k * (ℓ + 2) * n + n + k ≤ N * k * (N * k) * n + n + k := by gcongr
    _ < ((N * k) ^ 2 + 2) * n := by linarith
    _ ≤ n ^ 2 := by grw [h_sq, sq n]
    _ ≤ T.P ^ ℓ := h_sqrt

/-- A large degree `n` is greater than `1`, because `n ≥ (N k) ^ 5`. -/
lemma one_lt_degree (h_large : T.IsLargeDegree k n r θ) : 1 < n :=
  h_large.mul_pow_le_degree.trans_lt' (one_lt_pow₀ (by linarith [h_large.four_le_mul]) (by simp))

/-- A large degree `n` is less than the size `q` of the residue field, because `n ^ 4 ≤ q`. -/
lemma degree_lt_q (h_large : T.IsLargeDegree k n r θ) : n < T.q :=
  (lt_self_pow₀ h_large.one_lt_degree (by norm_num)).trans_le h_large.degree_pow_le

omit [NeZero N] in
/-- Under the size conditions `h_large`, `(N k log T.q) ^ 5 T.P ^ (3 r) ≤ θ n`: clear the
denominator in the degree condition `(N k log T.q / θ) ^ 5 T.P ^ (3 r) ≤ n` and use `θ ^ 5 ≤ θ`. -/
lemma mul_log_pow_mul_le (h_large : T.IsLargeDegree k n r θ) :
    (N * k * Real.log T.q) ^ 5 * T.P ^ (3 * r) ≤ θ * n := by
  have hθ : 0 < θ := h_large.proportion_pos
  calc (N * k * Real.log T.q) ^ 5 * T.P ^ (3 * r)
      = θ ^ 5 * ((N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r)) := by field_simp
    _ ≤ θ ^ 5 * n := by grw [h_large.le_degree]
    _ ≤ θ * n := by grw [pow_le_of_le_one hθ.le h_large.proportion_le_one (by norm_num)]

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `c₀ P ^ (2 r) ≤ n`, where
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` for the prime `p = T.p` of which `P` is a power. -/
lemma multinomialExponent_mul_le_degree (h_large : T.IsLargeDegree k n r θ) :
    (T.multinomialExponent k : ℝ) * T.P ^ (2 * r) ≤ n := by
  have h_degree := h_large.mul_log_pow_mul_le.trans
    (mul_le_of_le_one_left n.cast_nonneg h_large.proportion_le_one)
  simpa only [FrobeniusCycle.multinomialExponent, FrobeniusCycle.P, FrobeniusCycle.q] using
    multinomialExponent_mul_pow_le_of_degree_bound T.prime.two_le T.five_le_P
      T.two_le_card_letters h_large.two_le_rank h_degree

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `N c₀ ≤ c_div`, where
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` with `p = T.p`, and `c_div = divisorConstant N T.P k n
r = N n (1 / P ^ (2 r) + r ^ 2 / (k P))`. -/
lemma mul_multinomialExponent_le_divisorConstant (h_large : T.IsLargeDegree k n r θ) :
    (N * T.multinomialExponent k : ℝ) ≤ divisorConstant N T.P k n r := by
  exact mul_le_divisorConstant_of_mul_pow_le (Nat.cast_pos.1 (zero_lt_one.trans T.one_lt_P))
    h_large.multinomialExponent_mul_le_degree

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `8 N k c* P ^ (2 r) ≤ θ n`, where
`c* = defectThreshold k c = 3 k c` for the precision
`c = T.congruencePrecision k = 5 N k ^ 2 log_p q`, `p = T.p`. -/
lemma mul_defectThreshold_le_mul_degree (h_large : T.IsLargeDegree k n r θ) :
    8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) ≤ θ * n := by
  -- With `u = N k log q ≥ 27 N k` the left side is at most `180 N k ^ 3 u P ^ (2 r)`.
  set L : ℝ := Real.log T.q
  set u : ℝ := N * k * L
  have hL : 27 ≤ L := h_large.twenty_seven_le_log_q
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast T.two_le_card_letters
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast h_large.two_le_rank
  have hu : 27 * (N * k) ≤ u :=
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hL (by positivity))
  have hc : (T.congruencePrecision k : ℝ) ≤ 15 / 2 * (k * u) :=
    (T.congruencePrecision_le_mul_log k).trans_eq (by ring)
  have h_const : (180 : ℝ) ≤ 27 ^ 4 * N ^ 3 * k := by
    nlinarith [pow_le_pow_left₀ zero_le_two hN 3]
  have h_power : (180 * N * k ^ 3 : ℝ) ≤ u ^ 4 :=
    calc (180 * N * k ^ 3 : ℝ) ≤ 27 ^ 4 * N ^ 3 * k * N * k ^ 3 := by gcongr
      _ = (27 * (N * k)) ^ 4 := by ring
      _ ≤ u ^ 4 := by gcongr
  calc (8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) : ℝ)
      = 24 * N * k ^ 2 * T.congruencePrecision k * T.P ^ (2 * r) := by
        simp only [defectThreshold, Nat.cast_mul, Nat.cast_ofNat]
        ring
    _ ≤ 24 * N * k ^ 2 * (15 / 2 * (k * u)) * T.P ^ (2 * r) := by gcongr
    _ = 180 * N * k ^ 3 * u * T.P ^ (2 * r) := by ring
    _ ≤ u ^ 4 * u * T.P ^ (3 * r) := by
        gcongr
        exacts [T.one_lt_P.le, by norm_num]
    _ = u ^ 5 * T.P ^ (3 * r) := by ring
    _ ≤ θ * n := h_large.mul_log_pow_mul_le

end IsLargeDegree

end Sizes

end ValuationRing

end FrobeniusCycle

end HeckeColength

end
