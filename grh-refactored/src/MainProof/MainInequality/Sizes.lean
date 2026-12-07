module

public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights

/-! # Sizes -/

section Magnitudes

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

noncomputable section

open Real Set Finset Nat NeZero

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

section

variable {D}

variable [HasLogBound D u F l]

variable [HasLogBound D u G l']

end

public meta section

end

section

variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']

include D

end

/-- An upper exponent of the number `f` of infinite places of `E` is one of `#S` for every set `S`
of such places. -/
instance {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ S)

end AdmissibleData

end
end

end Magnitudes

section ScaleAndTowerBounds

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

open Real Set Parameters

variable {P : Parameters} (D : AdmissibleData P)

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
end

end ScaleAndTowerBounds

section ResidueCharacterOrder

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The number `q₂ = (q₀ d) ^ (s + 6)` with `s = D.towerExp`, which is the order of the residue
characters `D.chiMLocal w` at the chosen places, is at most `exp (log b / 9)`, where
`log b = D.logB`. -/
instance : D.HasLogUpper (P.q₂ D.towerExp) (D.logB / 9) := by
  -- `q₂` is at most a fixed power of `x`, and `log x ≤ log x₁` is negligible against `log b`.
  have h_scale : D.logX ≤ D.logX₁ := by grind [D.scale_inequalities]
  have h_pow : D.x ^ (33 * (P.q₀ * P.d)) ≤ exp (D.logB / 9) := by
    rw [← exp_nat_mul, exp_le_exp]
    calc _ ≤ (33 * (P.q₀ * P.d) : ℕ) * D.logX₁ := by gcongr
      _ ≤ D.logB / 9 := D.le_of_hasLogBound
  exact hasLogUpper_of_le_of_nonneg (D.q₂_le.trans h_pow) (Nat.cast_nonneg _)

end AdmissibleData

end
end

end ResidueCharacterOrder

section Weights

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section Weights

open Real Set

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {j : ℕ} (σ : D.Φ)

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

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` has `log κ_j ≤ log κ + 1 / x`, with
`κ = D.weight σ`. -/
lemma log_liftWeight_le {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    log (D.liftWeight j σ) ≤ log (D.weight σ) + D.x⁻¹ :=
  D.log_shiftedWeight_le (by omega) σ

end AdmissibleData

end Weights

end
end

end Weights
