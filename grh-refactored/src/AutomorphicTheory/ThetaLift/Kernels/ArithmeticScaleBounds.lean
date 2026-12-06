module

public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import NumberTheory.NumberFields.ClassField.Places.SUnitsAndClassNumber
public import NumberTheory.NumberFields.General.NumberTheory.EmbeddingsAndDifferent

import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith

/-!
# Logarithmic bounds for class numbers, scales and jet sizes

## Relation to the literature

Source: undetermined.
-/

open NumberFields

@[expose] public section



namespace NumberFields

open Real NumberField InfinitePlace

/-- Transfer an upper bound for the logarithm of the discriminant bound to the logarithm of the
class number of a totally complex field. The bound uses `[E : ℚ] = 2f` and
`|disc E| = rd_E^(2f)`, with `f` the number of infinite places. -/
lemma log_classNumber_le {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E] {x : ℝ}
    (h_size : let f := Core.numInfPlaces E
      Real.log ((2 ^ (2 * f) * (rootDiscr E ^ f) ^ 2) ^ (2 * f + 1)) ≤ x ^ 30) :
    Real.log (NumberField.classNumber E) ≤ x ^ 30 := by
  have h_discr : ((NumberField.discr E).natAbs : ℝ) = (rootDiscr E ^ Core.numInfPlaces E) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_discr_eq_rootDiscr_pow]
  have h_bound : (NumberField.classNumber E : ℝ) ≤
      (2 ^ (2 * Core.numInfPlaces E) * (rootDiscr E ^ Core.numInfPlaces E) ^ 2) ^
        (2 * Core.numInfPlaces E + 1) := by
    rw [← finrank_eq_two_mul_card_infinitePlace, ← h_discr]
    exact_mod_cast classNumber_le E
  exact (log_le_log (mod_cast NumberField.classNumber_pos E) h_bound).trans h_size

end NumberFields

namespace Real

/-- If `exp lower ≤ M` and `M / Ω ≤ exp upper` for `0 < Ω ≤ 1`, then
`log (M / Ω) ∈ [lower, upper]`. -/
lemma log_M_div_bigOmega_mem_Icc {M Ω lower upper : ℝ}
    (hΩ : 0 < Ω) (hΩ_upper : Ω ≤ 1)
    (hM : exp lower ≤ M) (h_ratio : M / Ω ≤ exp upper) :
    log (M / Ω) ∈ Set.Icc lower upper := by
  have h_lower : exp lower ≤ M / Ω :=
    hM.trans (le_div_self ((exp_pos lower).le.trans hM) hΩ hΩ_upper)
  exact ⟨(log_exp lower).symm.le.trans (log_le_log (exp_pos lower) h_lower),
    (log_le_log ((exp_pos lower).trans_le h_lower) h_ratio).trans_eq (log_exp upper)⟩

/-- If `1 ≤ M rd / (2π) ≤ exp logBound`, then `|log (M rd / (2π))| ≤ logBound`. -/
lemma abs_log_M_mul_rootDisc_le {M rd logBound : ℝ} (h_lower : 1 ≤ M * rd / (2 * π))
    (h_upper : M * rd / (2 * π) ≤ exp logBound) :
    |log (M * rd / (2 * π))| ≤ logBound := by
  rw [abs_of_nonneg (log_nonneg h_lower)]
  exact (log_le_log (one_pos.trans_le h_lower) h_upper).trans_eq (log_exp _)

end Real

namespace ThetaLift

open Real

/-- For `y ≤ a`, the logarithmic jet size is between `y * log q` and
`y * (log a + log q)`. -/
lemma jetSize_mem_Icc {q : ℝ} {y a : ℕ} (hya : y ≤ a) :
    jetRowSize q y ∈ Set.Icc (y * log q) (y * (log a + log q)) := by
  have h_fact : log y.factorial ≤ y * log a := calc
    _ ≤ log ((a : ℝ) ^ y) := by
      gcongr
      grw [Nat.factorial_le_pow, Nat.cast_pow, hya]
    _ = _ := log_pow a y
  rw [jetRowSize, mul_add]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

end ThetaLift

end
