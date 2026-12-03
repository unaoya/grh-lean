module

public import New.NumberTheory.Levels.LevelN.LevelRange
public import New.Setting.Sizes.Weights

/-! # Bounds and congruences for level N -/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : Data P)

/-! ### The size and the residue class of the level `N` -/

/-- The logarithm of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, the lower end of the range
for the level. Here `κ̄` is the geometric mean of the weights at the `f = D.f` infinite places of
`E`, the principal level `M = D.M` is the product of the two primes `D.levelPrime 0` and
`D.levelPrime 1`, and `rd_E = D.rootDisc` is the root discriminant of `E`. -/
def logLevelTarget : ℝ :=
  D.m * ((∑ v : D.Φ, Real.log (D.weight v)) / D.f) +
    (D.m - 1) * Real.log (D.M * D.rootDisc / (2 * Real.pi)) - 15 / 2 * D.logB

/-- The number `D.logLevelTarget` is `CyclotomicTower.Parameters.logLevelMin` at the values given by the
data. -/
lemma logLevelTarget_eq_logLevelMin :
    D.logLevelTarget = P.logLevelMin D.towerExp D.m D.weight D.M D.logB :=
  rfl

/-- The prime level `N` of the data is chosen with `log N₋ ≤ log N ≤ log N₋ + √(log b)`, where
`log N₋ = D.logLevelTarget` is the logarithm of `κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`. This
lower end satisfies `m log b ≤ log N₋ ≤ 24 m log b`, for the number `m = D.m` of lifts and
`log b = D.logB`. -/
lemma logLevelTarget_mem_Icc : D.logLevelTarget ∈ Icc (D.m * D.logB) (24 * D.m * D.logB) := by
  have h_one_le_weight (τ : D.Φ) : (1 : ℝ) ≤ D.weight τ := D.le_of_hasLogBound
  have h_two_le_m : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  rw [logLevelTarget_eq_logLevelMin]
  exact P.logLevelMin_mem_Icc h_two_le_m D.le_of_hasLogBound
    (fun τ ↦ ⟨h_one_le_weight τ, D.weight_le_b τ⟩) D.M_mem_Icc D.le_of_hasLogBound

/-- The level `N` is `≡ 1` modulo `n = D.cyclotomicConductor = q₁ d`. Here `d` is the prime with
`K = ℚ(√-d)` and `q₁` is the order of the root of unity that generates `E` over `K`, so `E` lies in
`ℚ(ζ_n)`. -/
lemma N_modEq_one : D.N ≡ 1 [MOD D.cyclotomicConductor] :=
  D.N_modEq_one_q₂_sq.of_dvd ((q₁_mul_d_dvd_q₂ : D.cyclotomicConductor ∣ P.q₂ D.towerExp).pow
    two_ne_zero)

/-- The level `N` satisfies `log N₋ ≤ log N ≤ log N₋ + √(log b)`, where
`log N₋ = D.logLevelTarget`. -/
lemma log_N_mem_Icc_logLevelTarget :
    Real.log D.N ∈ Icc D.logLevelTarget (D.logLevelTarget + √D.logB) := by
  rw [logLevelTarget_eq_logLevelMin, M]
  exact D.log_N_mem

/-- The level `N` satisfies `m log b ≤ log N ≤ 30 m log b`. -/
lemma log_N_mem_Icc : Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  have h_sqrt : √D.logB ≤ 6 * D.m * D.logB := D.le_of_hasLogBound
  obtain ⟨h_min_ge, h_min_le⟩ := D.logLevelTarget_mem_Icc
  obtain ⟨h_log_ge, h_log_le⟩ := D.log_N_mem_Icc_logLevelTarget
  constructor <;> linarith

/-- The size of `log N`: `√x log b ≤ log N ≤ e³² √x log b` (upper bound for `u` true, lower for `u`
false), from `m log b ≤ log N ≤ 30 m log b` and `√x ≤ m ≤ 2 √x`. -/
instance {u : Bool} :
    D.HasLogBound u (Real.log D.N) (D.logX / 2 + Real.log D.logB + (if u then 32 else 0)) :=
  .of_mem_Icc (D.m * D.logB) (30 * D.m * D.logB) D.log_N_mem_Icc
    (by cases u <;> grind [D.scale_inequalities])

/-- The level `N` is prime. -/
instance : Fact D.N.Prime := ⟨D.N_prime⟩

/-- The level is large: `b¹⁰¹ ≤ N`. -/
instance : D.HasLogLower D.N (101 * D.logB) := by
  have h_log : 101 * D.logB ≤ Real.log D.N := D.le_of_hasLogBound
  exact D.hasLogLower_iff.2 ((Real.le_log_iff_exp_le (HasLogBound.pos D)).1 h_log)

end New.Data

end
