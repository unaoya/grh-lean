module

public import MainProof.Data.Sizes.Field

/-! # Bounds for the weights of the lift tower -/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Bounds for the weights κ and κ_j -/

section Weights

open Real Set

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {j : ℕ} (σ : D.Φ)

/-- The weight `κ = D.weight σ` of an infinite place `σ : D.Φ` of the field `E = D.E` satisfies
`a / x₁ ≤ κ ≤ a / x`, where `x ≤ x₁ ≤ b` are the scales of the data and `a = x b`. -/
lemma weight_mem_Icc : (D.weight σ : ℝ) ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  have h_le : (D.a / D.x₁ : ℝ) ≤ D.a / D.x := D.le_of_hasLogBound
  rw [cast_weight]
  split_ifs
  exacts [⟨h_le, le_rfl⟩, ⟨le_rfl, h_le⟩]

/-- The size of the weight: `b / x₁ ≤ κ ≤ b` (upper bound for `u` true, lower for `u` false). -/
instance {u : Bool} : D.HasLogBound u (D.weight σ) (D.logB + if u then 0 else -D.logX₁) :=
  .of_mem_Icc (D.a / D.x₁) (D.a / D.x) (D.weight_mem_Icc σ)
    (by cases u <;> grind [D.scale_inequalities])

/-- The weight `κ = D.weight σ` of an infinite place is at most the scale `b`. -/
lemma weight_le_b : (D.weight σ : ℝ) ≤ D.b :=
  (D.weight_mem_Icc σ).2.trans_eq <| by rw [cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX)]

/-- The weight `κ = D.weight σ` satisfies `κ + x⁴² ≤ 2 b`, for the scales `x ≤ b`. -/
lemma weight_add_x_pow_le_two_mul_b : (D.weight σ : ℝ) + D.x ^ 42 ≤ 2 * D.b := by
  have h_pow : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
  linarith [D.weight_le_b σ]

/-- The weight `κ = D.weight σ` is at most `κ_j - Δ / 2`, where
`κ_j = D.liftWeight j σ = κ + (j + 1/2) Δ` and `Δ / 2 = D.halfGap` is half the gap. -/
lemma weight_le_liftWeight_sub (j : ℕ) (σ : D.Φ) :
    (D.weight σ : ℝ) ≤ D.liftWeight j σ - D.halfGap := by
  have h_nonneg : (0 : ℝ) ≤ j * D.gap := by positivity
  rw [liftWeight_eq]
  push_cast
  linarith

/-- For `i ≤ 4 m` the shifted weight `D.shiftedWeight i σ = κ + (i + 1) Δ / 2` lies between `κ` and
`κ + x⁴²`, where `κ = D.weight σ` and `Δ / 2 = D.halfGap` is half the gap. -/
lemma shiftedWeight_mem_Icc {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    (D.shiftedWeight i σ : ℝ) ∈ Icc (D.weight σ : ℝ) (D.weight σ + D.x ^ 42) := by
  have h_gap : ((4 * D.m + 1) * D.halfGap : ℝ) ≤ D.x ^ 42 := D.le_of_hasLogBound
  have hi_real : (i : ℝ) ≤ 4 * D.m := mod_cast hi
  rw [shiftedWeight, SchurModule.shiftedWeightAt]
  push_cast
  exact ⟨le_add_of_nonneg_right (by positivity), by grw [hi_real, h_gap]⟩

/-- For `i ≤ 4 m` one has `log (D.shiftedWeight i σ) ≤ log κ + 1 / x`. -/
lemma log_shiftedWeight_le {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    log (D.shiftedWeight i σ) ≤ log (D.weight σ) + D.x⁻¹ := by
  have h_pos : (0 : ℝ) < D.weight σ := HasLogBound.pos D
  have h_pow : D.x ^ 42 ≤ D.weight σ * D.x⁻¹ := D.le_of_hasLogBound
  obtain ⟨h_lower, h_upper⟩ := D.shiftedWeight_mem_Icc hi σ
  rw [log_le_iff_le_exp (h_pos.trans_le h_lower), exp_add, exp_log h_pos]
  calc (D.shiftedWeight i σ : ℝ) ≤ D.weight σ + D.x ^ 42 := h_upper
    _ ≤ D.weight σ * (D.x⁻¹ + 1) := by linarith
    _ ≤ D.weight σ * exp D.x⁻¹ := by grw [add_one_le_exp]

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` is at most `κ + x⁴²`, with
`κ = D.weight σ`. -/
lemma liftWeight_le_weight_add {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ D.weight σ + D.x ^ 42 :=
  (D.shiftedWeight_mem_Icc (by omega) σ).2

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` is at most `2 b`. -/
lemma liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ 2 * D.b :=
  (D.liftWeight_le_weight_add hj σ).trans (D.weight_add_x_pow_le_two_mul_b σ)

/-- The size of `κ₀ = D.liftWeight 0 σ`: it is at most `2 b`, so at most `exp (2 + log b)`. -/
instance : D.HasLogUpper (D.liftWeight 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.liftWeight_le_two_mul_b (Nat.zero_le (2 * D.m)) σ)
    (D.liftWeight 0 σ).cast_nonneg

/-- A lower bound `exp l ≤ κ` for the weight `κ = D.weight σ` gives `exp l ≤ κ_j` for the shifted
weight `κ_j = D.liftWeight j σ`, because `κ ≤ κ_j`. -/
instance {l : ℝ} [D.HasLogLower (D.weight σ) l] : D.HasLogLower (D.liftWeight j σ) l :=
  D.hasLogLower_of_le <| (D.weight_le_liftWeight_sub j σ).trans
    (sub_le_self _ D.halfGap.cast_nonneg)

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` has `log κ_j ≤ log κ + 1 / x`, with
`κ = D.weight σ`. -/
lemma log_liftWeight_le {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    log (D.liftWeight j σ) ≤ log (D.weight σ) + D.x⁻¹ :=
  D.log_shiftedWeight_le (by omega) σ

end AdmissibleData

end Weights

namespace AdmissibleData

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : AdmissibleData P)

/-- The size of `Ω = exp (γ - Re L'/L(1, χ_K)) * (2 π / rd_E)`: one has `x⁻¹³ ≤ Ω ≤ 1` (upper bound
for `u` true, lower for `u` false). Here `γ` is Euler's constant, `χ_K` is the quadratic character
of `K = ℚ(√-d)` for the prime `d = P.d`, and `rd_E` is the root discriminant of the field
`E = P.E s` of the data, where `s = D.towerExp` is the exponent with `2 ^ s = m ^ 22`. -/
instance {u : Bool} : D.HasLogBound u (P.bigOmega D.towerExp) (if u then 0 else -13 * D.logX) := by
  -- instance search finds `1 ≤ 2 π ≤ exp 6` and `x ^ 10 ≤ rd_E ≤ x ^ 12`; it remains to
  -- compare exponents, and the constants are small against `log x`
  have h_small : |chowlaSelbergConst P.d| + 6 ≤ D.logX := by
    grind [constantBound, Finset.sum_nonneg, D.scale_inequalities]
  unfold bigOmega
  exact .of_lower_of_upper (by grind)

end AdmissibleData

end
