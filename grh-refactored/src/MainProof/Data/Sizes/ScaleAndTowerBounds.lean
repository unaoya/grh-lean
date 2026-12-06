module

public import MainProof.Data.Sizes.Magnitudes

/-!
# Bounds for the scales and the tower exponent

For admissible data, this file compares the logarithmic scales and bounds the degree of the CM
field and the auxiliary integer `q₂` using the exponent of the tower.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

open Real Set Parameters

variable {P : Parameters} (D : AdmissibleData P)

/-! ### Scales and the exponent of the tower -/

/-- The exponent `s = D.towerExp` of the tower of admissible data `D`, for which `2 ^ s = m ^ 22`
with `m = D.m ≥ 2`, is not zero. -/
lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  rw [D.binaryPowerIndex_spec.2]
  positivity

/-- The scales `x₁` and `b` of admissible data satisfy `x₁ ^ (3 l₀²) ≤ √b`, where `l₀` is the least
power of `3` above `27 s` and `s` is the exponent of the tower. -/
lemma x₁_pow_le_sqrt_b : D.x₁ ^ (3 * l₀ D.towerExp ^ 2) ≤ √D.b := by
  have hl₀_le : (l₀ D.towerExp : ℝ) ≤ 81 * D.towerExp := mod_cast l₀_le_mul D.towerExp_ne_zero
  have h_logX₁_pos : 0 < D.logX₁ := HasLogBound.pos D
  rw [x₁, b, ← exp_nat_mul, ← exp_half, exp_le_exp]
  push_cast
  -- By sizes: `s ≤ 32 log x`, `log x ≤ log x₁`, `(log x₁) ^ 6 ≤ log b`, and `log x₁` is large.
  calc 3 * (l₀ D.towerExp : ℝ) ^ 2 * D.logX₁ ≤ 3 * (81 * D.towerExp) ^ 2 * D.logX₁ := by gcongr
    _ ≤ D.logB / 2 := D.le_of_hasLogBound

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`DiscreteSeries.columnStageRank_even`). -/

/-- The rank `m = D.m` and the exponent `s = D.towerExp` of the field `E = P.E s` of the data `D`
satisfy `m ^ 22 = 2 ^ s`. -/
lemma m_pow_eq_two_pow_towerExp : D.m ^ 22 = 2 ^ D.towerExp := by
  rw [D.binaryPowerIndex_spec.2, pow_mul]
  exact congrArg (· ^ 22) D.binaryPowerIndex_spec.1

/-- The number `m` of successive theta lifts of admissible data, a power of `2`, satisfies
`m ^ 594 ≤ 2 ^ l₀`. The exponent `594 = 22 * 27` combines `m ^ 22 = 2 ^ s`, where
`s = D.towerExp`, with the bound `27 * s < l₀ s` from the definition of `l₀`. -/
lemma m_pow_le_two_pow_l₀ : D.m ^ 594 ≤ 2 ^ l₀ D.towerExp :=
  calc D.m ^ 594 = (D.m ^ 22) ^ 27 := by rw [← pow_mul]
    _ = 2 ^ (27 * D.towerExp) := by rw [m_pow_eq_two_pow_towerExp, ← pow_mul, mul_comm]
    _ ≤ 2 ^ l₀ D.towerExp := Nat.pow_le_pow_right two_pos (mul_lt_l₀ D.towerExp).le

/-- The number `f` of infinite places of the field `E = K(ζ_{q₁})`, `K = ℚ(√-d)`, satisfies
`m ^ 22 ≤ f ≤ q₁`. Here `m` is the number of successive theta lifts, a power of `2` with
`m ^ 22 = 2 ^ s` for `s = D.towerExp`, and `q₁ = 3 l₀ 2 ^ s q₀` is the order of the root of unity,
with `l₀` the least power of `3` above `27 s` and `q₀` the fixed modulus of the parameters. -/
lemma f_mem_Icc : D.f ∈ Icc (D.m ^ 22) D.q₁ := by
  rw [show D.f = towerDeg D.towerExp * P.q₀.totient from P.numInfPlaces_E D.towerExp]
  constructor
  · calc D.m ^ 22 = 2 ^ D.towerExp := D.m_pow_eq_two_pow_towerExp
      _ ≤ towerDeg D.towerExp := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ towerDeg D.towerExp * P.q₀.totient := Nat.le_mul_of_pos_right _ (NeZero.pos _)
  · rw [q₁, Parameters.q₁, mul_comm P.q₀]
    exact Nat.mul_le_mul_left _ (Nat.totient_le _)

/-- The number `f` of infinite places of the field `E` of the data is even. -/
lemma f_even : Even D.f := by
  rw [f, P.numInfPlaces_E, towerDeg]
  simp [Nat.even_pow, D.towerExp_ne_zero]

/-- The modulus `q₂ s = (q₀ d) ^ (s + 6)` is at most `x ^ (33 q₀ d)`. Here `q₀`, a multiple of
`1680`, and the prime `d` with `K = ℚ(√-d)` are the fixed parameters, `s` is the exponent of the
tower and `x = exp logX` is the length of the prime sum. -/
lemma q₂_le : (P.q₂ D.towerExp : ℝ) ≤ D.x ^ (33 * (P.q₀ * P.d)) := by
  have h_exponent : (D.towerExp + 6 : ℝ) ≤ 33 * D.logX := by
    linarith [D.towerExp_le, D.constantBound_le, D.mul_log_logB_le_logX,
      (le_constantBound (P := P)).1]
  let q : ℕ := P.q₀ * P.d
  have hq : 0 < (q : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (NeZero.pos _) P.d_prime.pos)
  have h_log : log q ≤ (q : ℝ) :=
    (log_le_sub_one_of_pos hq).trans (sub_le_self _ zero_le_one)
  calc
    (P.q₂ D.towerExp : ℝ) = exp ((D.towerExp + 6 : ℕ) * log q) := by
      rw [exp_nat_mul, exp_log hq, q₂, Nat.cast_pow]
    _ ≤ exp (33 * D.logX * q) := by
      apply exp_le_exp.2
      exact (mul_le_mul_of_nonneg_left h_log (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_exponent) hq.le)
    _ = D.x ^ (33 * (P.q₀ * P.d)) := by simp [q, ← exp_nat_mul, mul_right_comm]

end AdmissibleData
