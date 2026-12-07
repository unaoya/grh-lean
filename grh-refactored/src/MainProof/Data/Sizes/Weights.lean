module

public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-! # Weights -/

/-! ## 重みの式 -/

section Magnitudes

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

noncomputable section

open Real Set Finset Nat NeZero

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-- At an infinite place `σ` of the number field `E` of the data (`D.Φ` is the type of these
places), the weight is `b` if `σ` lies in the set `D.bPlaces` of `b`-places and
`offWeight = a / x₁` otherwise. -/
lemma weight_eq_ite (σ : D.Φ) : D.weight σ = if σ ∈ D.bPlaces then D.natB else D.offWeight :=
  D.weight_eq σ

/-- Let `σ` be an infinite place of the number field `E` of the data, let `x`, `x₁`, `b` be the
three scales of the data and `a = x b`. As a real number, the weight of `σ` is `a / x` if `σ` lies
in the chosen set `D.bPlaces` of places, the `b`-places, and `a / x₁` otherwise. -/
lemma cast_weight (σ : D.Φ) : (D.weight σ : ℝ) = D.a / if σ ∈ D.bPlaces then D.x else D.x₁ := by
  rw [weight_eq_ite]
  split
  · rw [cast_natB, cast_a, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  · exact D.cast_offWeight

/-- Every weight `D.weight σ` is at most `D.natB + D.offWeight`, the sum of its two possible values:
`D.natB` (the scale `b` as a natural number) and `D.offWeight`. -/
lemma weight_le_natB_add_offWeight (σ : D.Φ) : D.weight σ ≤ D.natB + D.offWeight := by
  rw [weight_eq_ite]
  split <;> omega

/-- The weight `D.weight σ` of an infinite place `σ` of the number field `E` of the data is a
multiple of `q₁ = D.q₁`, the order of the root of unity that generates `E` over the imaginary
quadratic field `K = ℚ(√-d)`. -/
lemma q₁_dvd_weight (σ : D.Φ) : D.q₁ ∣ D.weight σ := by
  rw [weight_eq_ite]
  split
  · exact (dvd_mul_right D.q₁ D.natX₁).trans D.dvd_natB
  · exact Nat.dvd_div_of_mul_dvd ((mul_comm D.natX₁ D.q₁).dvd.trans D.q₁_mul_natX₁_dvd_a)

/-- Let `σ` be an infinite place of the number field `E` of the data and `κ(σ) = D.weight σ` the
natural number that the data assign to it. The number `D.liftWeight j σ`, the weight at `σ` of the
character used in step `j` of the chain of theta lifts, is `κ(σ) + j Δ + Δ / 2`, where
`Δ = D.gap = 2 r ^ 8` and `Δ / 2 = D.halfGap`. -/
lemma liftWeight_eq (j : ℕ) (σ : D.Φ) : D.liftWeight j σ = D.weight σ + j * D.gap + D.halfGap := by
  rw [AdmissibleData.WeightScales.liftWeight, SchurModule.liftWeightAt, SchurModule.shiftedWeightAt, AdmissibleData.TowerRanks.gap]
  ring
attribute [grind =] liftWeight_eq
/-- Increasing the index by `i` adds exactly `i * D.gap` to the weight. -/
lemma liftWeight_add (j : ℕ) (τ : D.Φ) (i : ℕ) :
    D.liftWeight (j + i) τ = D.liftWeight j τ + i * D.gap := by
  simp only [liftWeight_eq]
  ring

/-- One more step adds `D.gap` to the weight. -/
lemma liftWeight_succ (j : ℕ) (τ : D.Φ) : D.liftWeight (j + 1) τ = D.liftWeight j τ + D.gap := by
  rw [liftWeight_add, one_mul]

end AdmissibleData

end
end

end Magnitudes

/-! ## 重みの大きさ -/

section Weights

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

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
  rw [AdmissibleData.WeightScales.shiftedWeight, SchurModule.shiftedWeightAt]
  push_cast
  exact ⟨le_add_of_nonneg_right (by positivity), by grw [hi_real, h_gap]⟩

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

end AdmissibleData

end Weights

end
end

end Weights
