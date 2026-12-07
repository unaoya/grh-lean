module

public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Size
public import NumberTheory.CyclotomicTower.Setting.Parameters.SparsePlacesAndLevelBounds
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-! # LevelPrimes -/

/-! ## p₀・p₁・M・N -/

section Magnitudes

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

noncomputable section

open Real Set Finset Nat NeZero

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-- The primes `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` are `≡ 1` modulo `q₁ d`. Here `q₀` and
`d` are the modulus and the prime of the parameters `P`, `s = D.towerExp` is the exponent of the
data with `2 ^ s = m ^ 22`, and `q₁ = P.q₁ s` is `q₀ * 3 ^ (Nat.log 3 s + 5) * 2 ^ s`. -/
lemma levelPrime_modEq_one (i : Fin 2) : D.levelPrime i ≡ 1 [MOD P.q₁ D.towerExp * P.d] :=
  (D.levelPrime_modEq_one_q₂_sq i).of_dvd (Parameters.q₁_mul_d_dvd_q₂.pow two_ne_zero)

/-- For the exponent `s = D.towerExp` of the data, the square of `P.q₂ s = (q₀ d) ^ (s + 6)`
divides `p₀ - 1` and `p₁ - 1`, where `p₀`, `p₁` are the primes `D.levelPrime i`. -/
lemma dvd_levelPrime_sub_one (i : Fin 2) : P.q₂ D.towerExp ^ 2 ∣ D.levelPrime i - 1 :=
  (Nat.modEq_iff_dvd' (D.levelPrime_prime i).one_le).1 (D.levelPrime_modEq_one_q₂_sq i).symm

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

/-- The primes `p₀`, `p₁` lie between `b¹⁰` and `b¹¹`. -/
instance (i : Fin 2) : HasLogBound D u (D.levelPrime i) ((if u then 11 else 10) * D.logB) :=
  .of_mem_Icc (D.b ^ 10) (D.b ^ 11) (D.levelPrime_mem i)
    (by cases u <;> grind [D.scale_inequalities])

/-- `b²⁰ ≤ M ≤ b²²` for `M = p₀ p₁`. -/
lemma M_mem_Icc : (D.M : ℝ) ∈ Set.Icc (D.b ^ 20) (D.b ^ 22) := by
  rw [AdmissibleData.LevelPrimes.M, cast_mul]
  constructor
  · grw [← (D.levelPrime_mem 0).1, ← (D.levelPrime_mem 1).1, ← pow_add]
  · grw [(D.levelPrime_mem 0).2, (D.levelPrime_mem 1).2, ← pow_add]

/-- `D.M`, the product `p₀ p₁` of the two primes `D.levelPrime i`, lies between `b²⁰` and `b²²`. -/
instance : HasLogBound D u D.M ((if u then 22 else 20) * D.logB) := by
  rw [AdmissibleData.LevelPrimes.M]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

end AdmissibleData

end
end

end Magnitudes

section Size

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Set

variable {P : Parameters} (D : AdmissibleData P)

/-- The size of `log N`: `√x log b ≤ log N ≤ e³² √x log b` (upper bound for `u` true, lower for `u`
false), from `m log b ≤ log N ≤ 30 m log b` and `√x ≤ m ≤ 2 √x`. -/
instance {u : Bool} :
    D.HasLogBound u (Real.log D.N) (D.logX / 2 + Real.log D.logB + (if u then 32 else 0)) := by
  have hm : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  obtain ⟨h_lower, h_upper⟩ := P.log_level_exp_bounds_of_window (s := D.towerExp) hm
    D.le_of_hasLogBound (fun τ ↦ ⟨D.le_of_hasLogBound, D.weight_le_b τ⟩) D.M_mem_Icc
    D.le_of_hasLogBound D.log_N_mem D.le_of_hasLogBound D.m_mem
  cases u
  · exact D.hasLogLower_iff.2 (by simpa only [Bool.false_eq_true, ite_false, add_zero] using h_lower)
  · exact D.hasLogUpper_iff.2 h_upper

/-- The level `N` is prime. -/
instance : Fact D.N.Prime := ⟨D.N_prime⟩

/-- The level is large: `b¹⁰¹ ≤ N`. -/
instance : D.HasLogLower D.N (101 * D.logB) := by
  have h_log : 101 * D.logB ≤ Real.log D.N := D.le_of_hasLogBound
  exact D.hasLogLower_iff.2 ((Real.le_log_iff_exp_le (HasLogBound.pos D)).1 h_log)

end AdmissibleData

end
end

end Size
