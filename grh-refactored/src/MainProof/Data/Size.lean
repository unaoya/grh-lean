module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Size
public import NumberTheory.CyclotomicTower.Setting.Parameters.SparsePlacesAndLevelBounds
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Weights

/-! # Bounds and congruences for level N -/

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
