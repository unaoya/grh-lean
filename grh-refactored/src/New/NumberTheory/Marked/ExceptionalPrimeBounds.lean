module

public import New.NumberTheory.PrimeSums.PrimeLossBounds

/-!
# Numerical bounds for the degree and the residue field at exceptional primes
-/

@[expose] public section

namespace Analysis

open Real

/-- The fourth power of the degree is at most the size of the residue extension
if its degree is at least `m` and the residue prime is at least three.
Formerly `New.Data.a_pow_four_le_pow_pow`. -/
lemma degree_pow_four_le_pow_pow {degree m p e N : ℕ} {L : ℝ}
    (h_degree : (degree : ℝ) ^ 4 ≤ exp (L * 5)) (h_m : L * 5 ≤ m)
    (hp : 3 ≤ p) (hm : m ≤ e * N) : degree ^ 4 ≤ (p ^ e) ^ N := by
  have h_pow : 3 ^ m ≤ (p ^ e) ^ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.pow_le_pow_left hp _)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  calc (degree : ℝ) ^ 4 ≤ exp (L * 5) := h_degree
    _ ≤ exp 1 ^ m := (exp_le_exp.2 h_m).trans_eq (exp_one_pow _).symm
    _ ≤ 3 ^ m := by grw [exp_one_lt_three.le]
    _ ≤ ((p ^ e) ^ N : ℕ) := mod_cast h_pow

/-- Compare the degree with the logarithm of the residue field and the power of
its prime-field factor. Formerly `New.Data.mul_log_pow_five_mul_pow_le_a`. -/
lemma mul_log_pow_five_mul_pow_le_degree {p e N k degree m f r R : ℕ} [Fact p.Prime]
    {L b : ℝ} (hL : 0 < L) (hp : (p : ℝ) < exp L) (he : e ≤ r) (hr : r ≤ R)
    (h_scale : exp L ^ (3 * R ^ 2) ≤ √b)
    (h_degree : ((N : ℝ) * k * (e * N * L) / (1 / (m ^ 2 * f))) ^ 5 * √b ≤ degree) :
    ((N : ℝ) * k * log ((p ^ e) ^ N : ℕ) / (1 / (m ^ 2 * f))) ^ 5 *
      ((p ^ e : ℕ) : ℝ) ^ (3 * r) ≤ degree := by
  have h_log : log ((p ^ e) ^ N : ℕ) ≤ e * N * L := by
    rw [← pow_mul, Nat.cast_pow, log_pow, Nat.cast_mul]
    gcongr
    exact (log_le_iff_le_exp (Nat.cast_pos.2 (Fact.out : p.Prime).pos)).2 hp.le
  have h_pow : (exp L ^ e) ^ (3 * r) ≤ √b := by
    have h_exp : e * (3 * r) ≤ 3 * R ^ 2 := by
      calc e * (3 * r) = 3 * (e * r) := by ring
        _ ≤ 3 * (R * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (he.trans hr) hr)
        _ = 3 * R ^ 2 := by rw [sq]
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (one_le_exp hL.le) h_exp).trans h_scale
  calc ((N : ℝ) * k * log ((p ^ e) ^ N : ℕ) / (1 / (m ^ 2 * f))) ^ 5 *
        ((p ^ e : ℕ) : ℝ) ^ (3 * r)
      ≤ ((N : ℝ) * k * (e * N * L) / (1 / (m ^ 2 * f))) ^ 5 * √b := by
        grw [h_log, Nat.cast_pow, hp, h_pow]
    _ ≤ (degree : ℝ) := h_degree

/-- Bound the sum of the two inverse-power terms with `r = p.clog m`.
Formerly `New.Data.three_mul_card_mul_inverse_powers_le`. -/
lemma three_mul_card_mul_inverse_powers_le {p e N ℓ k degree m : ℕ} [hp : Fact p.Prime]
    (hm : (0 : ℝ) < m) (hk : (0 : ℝ) < k)
    (h_rank : (p.clog m ^ 2 * m : ℝ) ≤ k)
    (he_pos : 0 < e) (he : e ≤ p.clog m) (hℓ : ℓ + ℓ = N) :
    let r := p.clog m
    3 * ((N : ℝ) * degree * (1 / ((p ^ e : ℕ) : ℝ) ^ (2 * r) +
      (r : ℝ) ^ 2 / (k * (p ^ e : ℕ)))) ≤ 12 * (degree * ℓ : ℕ) / (m * p) := by
  -- Each term of the sum is at most `1 / (m * p)`.
  set r : ℕ := p.clog m
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_le : p ≤ (p ^ e : ℕ) := Nat.le_self_pow he_pos.ne' p
  have hP_pos : (0 : ℝ) < (p ^ e : ℕ) := hp_pos.trans_le (mod_cast hp_le)
  have h_first : m * p ≤ (p ^ e : ℕ) ^ (2 * r) :=
    calc m * p ≤ p ^ r * p ^ r :=
          Nat.mul_le_mul (Nat.le_pow_clog hp.out.one_lt m)
            (Nat.le_self_pow (he_pos.trans_le he).ne' p)
      _ = p ^ (2 * r) := by rw [two_mul, pow_add]
      _ ≤ (p ^ e : ℕ) ^ (2 * r) := Nat.pow_le_pow_left hp_le _
  have h_second : (r ^ 2 / (k * (p ^ e : ℕ)) : ℝ) ≤ 1 / (m * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    exact mul_le_mul h_rank (mod_cast hp_le) hp_pos.le hk.le
  calc
    _ ≤ 3 * ((N : ℝ) * degree * (1 / (m * p) + 1 / (m * p))) := by
      gcongr
      exact_mod_cast h_first
    _ = 12 * (degree * ℓ : ℕ) / (m * p) := by
      have hN : (N : ℝ) = ℓ + ℓ := by exact_mod_cast hℓ.symm
      rw [hN]
      push_cast
      ring

end Analysis
