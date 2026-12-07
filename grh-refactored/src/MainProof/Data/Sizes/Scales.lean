module

public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import MainProof.Data.Sizes.LogBound

/-! # Scales -/

/-! ## x・x₁・b と a・B -/

section Magnitudes

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

noncomputable section

open Real Set Finset Nat NeZero

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-- The five inequalities between the scales of the data, as one statement. They say that
`10¹² P.constantBound ≤ log log b`, `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`(log x₁) ^ 6 ≤ log b`. -/
lemma scale_inequalities :
    1e12 * P.constantBound ≤ log D.logB ∧
    100 * log D.logB ≤ D.logX ∧
    1e6 * D.logX ≤ D.logX₁ ∧
    1e6 * D.logX₁ ≤ D.logB ∧
    6 * log D.logX₁ ≤ log D.logB :=
  ⟨D.constantBound_le, D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX₁_le_logB,
    D.log_logX₁_le_log_logB⟩

/-- As a real number, `D.a` is the product of the scales `D.x` and `D.b`. -/
lemma cast_a : (D.a : ℝ) = D.x * D.b := by
  rw [AdmissibleData.WeightScales.a, cast_mul, ← D.exp_logX, ← D.exp_logB]

/-- `q₁ x₁` divides `a = x b`. Here `x₁ = D.natX₁` is the second scale of the data and
`q₁ = D.q₁` is the order of the root of unity that generates the field `E` of the data over `K`. -/
lemma q₁_mul_natX₁_dvd_a : D.q₁ * D.natX₁ ∣ D.a := D.dvd_natB.mul_left D.natX

/-- The division in `offWeight = a / x₁` is exact, so `offWeight` is this quotient as a real
number. -/
lemma cast_offWeight : (D.offWeight : ℝ) = D.a / D.x₁ := by
  rw [AdmissibleData.WeightScales.offWeight, cast_div_charZero ((dvd_mul_left D.natX₁ D.q₁).trans D.q₁_mul_natX₁_dvd_a),
    ← D.exp_logX₁]

/-- The natural number `D.natB` is the scale `D.b` as a real number. -/
lemma cast_natB : (D.natB : ℝ) = D.b := D.exp_logB.symm

section

variable {D}

variable [HasLogBound D u F l]

variable [HasLogBound D u G l']

/-- `log b` has the exponent `log log b`, in both directions. -/
instance : HasLogBound D u D.logB (Real.log D.logB) := by
  grind [D.scale_inequalities, HasLogBound, exp_log]

/-- `log x₁` has the exponent `log log x₁`, in both directions. -/
instance : HasLogBound D u D.logX₁ (Real.log D.logX₁) := by
  grind [D.scale_inequalities, HasLogBound, exp_log]

/-- The exponent `s = D.towerExp`, which satisfies `2 ^ s = m ^ 22`, is at most `log x₁`, since
`s ≤ 32 log x` and `10⁶ log x ≤ log x₁`. -/
instance : D.HasLogUpper D.towerExp (Real.log D.logX₁) := by
  grind [D.scale_inequalities, HasLogBound, exp_log, AdmissibleData.TowerRanks.towerExp_le]

/-- If `exp l' ≤ F ≤ exp l`, then `|log F| ≤ max l (-l')`. The upper exponent given here for
`log F` comes from the bound `max l (-l') ≤ 99 log b + exp (max l (-l') - 99 log b)`. -/
instance (priority := low) [D.HasLogUpper F l] [D.HasLogLower F l'] :
    D.HasLogUpper (Real.log F) (max (99 + Real.log D.logB) (max l (-l') - 99 * D.logB) + 1) := by
  have h_pos : 0 < F := HasLogBound.pos D
  have h_lower : l' ≤ Real.log F :=
    (le_log_iff_exp_le h_pos).2 (D.hasLogLower_iff.1 inferInstance)
  have h_upper : Real.log F ≤ l :=
    (log_le_iff_le_exp h_pos).2 ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))
  have h_abs : |Real.log F| ≤ max l (-l') :=
    abs_le.2 ⟨by linarith [le_max_right l (-l')], h_upper.trans (le_max_left l (-l'))⟩
  -- `y ≤ exp y` for `y = max l (-l') - 99 * logB`
  have h_le : |Real.log F| ≤ 99 * D.logB + exp (max l (-l') - 99 * D.logB) := by
    linarith [add_one_le_exp (max l (-l') - 99 * D.logB)]
  exact hasLogUpper_of_abs_le h_le

end

public meta section

end

section

variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']

include D

end

/-- The constant `P.constantBound` is at most `log b`, since `10¹² P.constantBound ≤ log log b`. -/
instance : D.HasLogUpper P.constantBound (Real.log D.logB) := by
  grind [scale_inequalities, HasLogBound, exp_log]

/-- The exponents of `m ^ 22` are those of `2 ^ s`, for the exponent `s = D.towerExp` of the data,
which satisfies `2 ^ s = m ^ 22`. -/
instance [HasLogBound D u (D.m ^ 22) l] : HasLogBound D u (ofNat(2) ^ D.towerExp) l := by
  -- `m = 2 ^ (e + 1)` and `s = 22 * (e + 1)`, so `2 ^ s = m ^ 22`
  obtain ⟨hm, hs⟩ := D.binaryPowerIndex_spec
  generalize rankPowerIndex 2 D.m = e at hm hs
  have h_pow : (2 : ℝ) ^ D.towerExp = D.m ^ 22 := by simp [← hm, hs, pow_mul]
  rwa [h_pow]

/-- `a = x b` has the exponent `log b + log x`. -/
instance : HasLogBound D u D.a (D.logB + D.logX) := by
  rw [cast_a]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The weight `D.natB` at the `b`-places, which is the scale `b`, has the exponent `log b`. -/
instance : HasLogBound D u D.natB D.logB := by
  rw [cast_natB]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- `offWeight = a / x₁` has the exponent `log b - log x₁ + log x`. -/
instance : HasLogBound D u D.offWeight (D.logB - D.logX₁ + D.logX) := by
  rw [cast_offWeight]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

end AdmissibleData

end
end

end Magnitudes

/-! ## 塔の指数・f・q₂ -/

section ScaleAndTowerBounds

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

open Real Set Parameters

variable {P : Parameters} (D : AdmissibleData P)

/-- The exponent `s = D.towerExp` of the tower of admissible data `D`, for which `2 ^ s = m ^ 22`
with `m = D.m ≥ 2`, is not zero. -/
lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  rw [D.binaryPowerIndex_spec.2]
  positivity

/-- The rank `m = D.m` and the exponent `s = D.towerExp` of the field `E = P.E s` of the data `D`
satisfy `m ^ 22 = 2 ^ s`. -/
lemma m_pow_eq_two_pow_towerExp : D.m ^ 22 = 2 ^ D.towerExp := by
  rw [D.binaryPowerIndex_spec.2, pow_mul]
  exact congrArg (· ^ 22) D.binaryPowerIndex_spec.1.symm

end AdmissibleData
end

end ScaleAndTowerBounds
