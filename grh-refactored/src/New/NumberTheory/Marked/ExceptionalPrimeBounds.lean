module

public import New.NumberTheory.PrimeSums.PrimeLossBounds

/-!
# Numerical bounds for the degree and the residue field at exceptional primes
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

open Real Nat

variable {P : Parameters} (D : Data P)

/-- The fourth power of `D.a` is at most `(p ^ e) ^ N` when `e * N ≥ D.m` and `p ≥ 3`. -/
lemma a_pow_four_le_pow_pow {p e N : ℕ} (h_three : 3 ≤ p) (hm_le : D.m ≤ e * N) :
    D.a ^ 4 ≤ (p ^ e) ^ N := by
  have h_pow : 3 ^ D.m ≤ ((p ^ e) ^ N : ℕ) := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by norm_num) hm_le).trans (Nat.pow_le_pow_left (by lia) _)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  calc (D.a : ℝ) ^ 4 ≤ exp (D.logB * 5) := D.le_of_hasLogBound
    _ ≤ exp 1 ^ D.m := (exp_le_exp.2 D.le_of_hasLogBound).trans_eq (exp_one_pow _).symm
    _ ≤ 3 ^ D.m := by grw [exp_one_lt_three.le]
    _ ≤ ((p ^ e) ^ N : ℕ) := mod_cast h_pow

/-- Compare the degree `D.a` with the logarithm of the residue field of size `(p ^ e) ^ N`
and the power `(p ^ e) ^ (3 * D.ceilLogLifts p)`. -/
lemma mul_log_pow_five_mul_pow_le_a {p e N : ℕ} [hp_prime : Fact p.Prime] (hp : p < D.x₁)
    (hfrobExp_le : e ≤ D.ceilLogLifts p) (hN_le : N ≤ Fintype.card D.Φ) :
    ((N : ℝ) * D.k * Real.log ((p ^ e) ^ N : ℕ) / (1 / (D.m ^ 2 * D.f))) ^ 5 *
      ((p ^ e : ℕ) : ℝ) ^ (3 * D.ceilLogLifts p) ≤ D.a := by
  -- The final bound compares magnitudes; it uses `hfrobExp_upper` and `hN_upper`.
  have hfrobExp_upper : D.HasLogUpper e (Real.log D.logX₁) :=
    D.hasLogUpper_of_le hfrobExp_le
  have hN_upper : D.HasLogUpper N (11 * D.logX + (Real.log D.logB / 5 + P.constantBound)) :=
    D.hasLogUpper_of_le hN_le
  have h_logX₁ : 0 < D.logX₁ := HasLogBound.pos D
  have h_log : Real.log ((p ^ e) ^ N : ℕ) ≤ e * N * D.logX₁ := by
    rw [← pow_mul, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
    gcongr
    exact (log_le_iff_le_exp (Nat.cast_pos.2 hp_prime.out.pos)).2 hp.le
  have h_pow : (D.x₁ ^ e) ^ (3 * D.ceilLogLifts p) ≤ √D.b := by
    have h_exp : e * (3 * D.ceilLogLifts p) ≤ 3 * l₀ D.towerExp ^ 2 := by
      grw [hfrobExp_le, (ceilLogLifts_le_l₀ : D.ceilLogLifts p ≤ l₀ D.towerExp), sq,
        mul_left_comm]
    calc (D.x₁ ^ e) ^ (3 * D.ceilLogLifts p) = D.x₁ ^
           (e * (3 * D.ceilLogLifts p)) :=
          (pow_mul _ _ _).symm
      _ ≤ D.x₁ ^ (3 * l₀ D.towerExp ^ 2) := pow_le_pow_right₀ (one_le_exp h_logX₁.le) h_exp
      _ ≤ √D.b := D.x₁_pow_le_sqrt_b
  calc ((N : ℝ) * D.k * Real.log ((p ^ e) ^ N : ℕ) / (1 / (D.m ^ 2 * D.f))) ^ 5 *
        ((p ^ e : ℕ) : ℝ) ^ (3 * D.ceilLogLifts p)
      ≤ ((N : ℝ) * D.k * (e * N * D.logX₁) / (1 / (D.m ^ 2 * D.f))) ^ 5 * √D.b := by
        grw [h_log, Nat.cast_pow, hp, h_pow]
    _ ≤ (D.a : ℝ) := D.le_of_hasLogBound

/-- Bound the sum of (1/(p^e)^{2r}) and (r^2/(k p^e)), with `r = D.ceilLogLifts p`,
after multiplication by `3 * N * D.a`. -/
lemma three_mul_card_mul_inverse_powers_le {p e N ℓ : ℕ} [hp : Fact p.Prime]
    (hfrobExp_pos : 0 < e) (hfrobExp_le : e ≤ D.ceilLogLifts p) (hℓ : ℓ + ℓ = N) :
    let r := D.ceilLogLifts p
    3 * ((N : ℝ) * D.a * (1 / ((p ^ e : ℕ) : ℝ) ^ (2 * r) +
      (r : ℝ) ^ 2 / (D.k * (p ^ e : ℕ)))) ≤ 12 * (D.a * ℓ : ℕ) / (D.m * p) := by
  -- Each of the two terms in the sum is at most `1 / (m p)`.
  set r : ℕ := D.ceilLogLifts p
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk_pos : (0 : ℝ) < D.k := HasLogBound.pos D
  have hp_le : p ≤ (p ^ e : ℕ) := Nat.le_self_pow hfrobExp_pos.ne' p
  have hP_pos : (0 : ℝ) < (p ^ e : ℕ) := hp_pos.trans_le (mod_cast hp_le)
  have h_first : D.m * p ≤ (p ^ e : ℕ) ^ (2 * r) :=
    calc D.m * p ≤ p ^ r * p ^ r :=
          Nat.mul_le_mul (le_pow_clog hp.out.one_lt D.m)
            (Nat.le_self_pow (hfrobExp_pos.trans_le hfrobExp_le).ne' p)
      _ = p ^ (2 * r) := by rw [two_mul, pow_add]
      _ ≤ (p ^ e : ℕ) ^ (2 * r) := Nat.pow_le_pow_left hp_le _
  have h_second : (r ^ 2 / (D.k * (p ^ e : ℕ)) : ℝ) ≤ 1 / (D.m * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    exact mul_le_mul (D.le_of_hasLogBound : (r ^ 2 * D.m : ℝ) ≤ D.k) (mod_cast hp_le) hp_pos.le
      hk_pos.le
  calc
    _ ≤ 3 * ((N : ℝ) * D.a * (1 / (D.m * p) + 1 / (D.m * p))) := by
      gcongr
      exact_mod_cast h_first
    _ = 12 * (D.a * ℓ : ℕ) / (D.m * p) := by
      have hN : (N : ℝ) = ℓ + ℓ := by exact_mod_cast hℓ.symm
      rw [hN]
      push_cast
      ring

end New.Data
