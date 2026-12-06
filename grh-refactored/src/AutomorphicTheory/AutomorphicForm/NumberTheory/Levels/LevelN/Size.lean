module

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower
public import NumberTheory.CyclotomicTower.Setting.Parameters.SparsePlacesAndLevelBounds

import Mathlib.Tactic.Linarith

/-!
# Congruence and logarithmic window for level N

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower

@[expose] public section


noncomputable section

namespace CyclotomicTower.Parameters

/-- A congruence to one modulo `q₂²` implies a congruence to one modulo the
cyclotomic conductor. -/
lemma modEq_one_of_q₂_sq {P : Parameters} {s N : ℕ}
    (h_mod : N ≡ 1 [MOD P.q₂ s ^ 2]) :
    N ≡ 1 [MOD P.q₁ s * P.d] :=
  h_mod.of_dvd (q₁_mul_d_dvd_q₂.pow two_ne_zero)

end CyclotomicTower.Parameters

namespace NumberFields

open Set

/-- A window of width `√L` over a lower endpoint between `m L` and `24 m L`
places `log N` between `m L` and `30 m L` if `√L ≤ 6 m L`. -/
lemma log_level_mem_Icc_of_window {N m : ℕ} {L lower : ℝ}
    (h_min : lower ∈ Icc (m * L) (24 * m * L))
    (h_window : Real.log N ∈ Icc lower (lower + √L))
    (h_sqrt : √L ≤ 6 * m * L) :
    Real.log N ∈ Icc (m * L) (30 * m * L) := by
  obtain ⟨h_min_ge, h_min_le⟩ := h_min
  obtain ⟨h_log_ge, h_log_le⟩ := h_window
  constructor <;> linarith

end NumberFields

namespace CyclotomicTower.Parameters

open NumberFields Real Set

/-- The level window gives exponential lower and upper bounds on the logarithm
of the level when the number of lifts is between `exp (x / 2)` and twice that
quantity. The same bound applies to the absolute value at the upper endpoint. -/
lemma log_level_exp_bounds_of_window (P : Parameters) {s m M N : ℕ} {κ : P.Φ s → ℕ}
    {L x : ℝ} (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (h_conductor : (P.q₁ s * P.d : ℕ) ≤ exp L)
    (h_window : log N ∈ Icc (P.logLevelMin s m κ M L) (P.logLevelMin s m κ M L + √L))
    (h_sqrt : √L ≤ 6 * m * L) (h_scale : (m : ℝ) ∈ Icc (exp (x / 2)) (2 * exp (x / 2))) :
    exp (x / 2 + log L) ≤ log N ∧ |log N| ≤ exp (x / 2 + log L + 32) := by
  have h_interval := log_level_mem_Icc_of_window
    (P.logLevelMin_mem_Icc hm hL hκ hM h_conductor) h_window h_sqrt
  have hL_pos : 0 < L := by linarith
  have h_lower : exp (x / 2 + log L) ≤ log N := by
    rw [exp_add, exp_log hL_pos]
    exact (mul_le_mul_of_nonneg_right h_scale.1 hL_pos.le).trans h_interval.1
  have h_sixty : (60 : ℝ) ≤ exp 32 := calc
    60 ≤ (1 + 16) ^ 2 := by norm_num
    _ ≤ exp 16 ^ 2 := pow_le_pow_left₀ (by norm_num) (by simpa [add_comm] using add_one_le_exp (16 : ℝ)) 2
    _ = exp 32 := by rw [← exp_nat_mul]; norm_num
  refine ⟨h_lower, ?_⟩
  rw [abs_of_pos ((exp_pos _).trans_le h_lower), exp_add, exp_add, exp_log hL_pos]
  calc
    log N ≤ 30 * m * L := h_interval.2
    _ ≤ 30 * (2 * exp (x / 2)) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_scale.2 (by norm_num)) hL_pos.le
    _ = (exp (x / 2) * L) * 60 := by ring
    _ ≤ (exp (x / 2) * L) * exp 32 :=
      mul_le_mul_of_nonneg_left h_sixty (mul_nonneg (exp_pos _).le hL_pos.le)

end CyclotomicTower.Parameters

end
