module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmically weighted harmonic estimates

## Relation to the literature

Source: known.
-/

@[expose] public section

namespace Analysis

open Finset Real

/-- For `m ≠ 0`, a sum of `m` terms is at most `R` when each term is at most `R / m`. -/
lemma sum_range_le_of_le_div {m : ℕ} (hm : (m : ℝ) ≠ 0) {r : ℕ → ℝ} {R : ℝ}
    (h : ∀ j ∈ range m, r j ≤ R / m) : ∑ j ∈ range m, r j ≤ R := by
  calc _ ≤ ∑ _j ∈ range m, R / m := sum_le_sum h
    _ = R := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm]

private lemma sum_inv_Icc_floor_le (X : ℝ) (hX : 1 ≤ X) :
    ∑ c ∈ Icc 1 ⌊X⌋₊, (c : ℝ)⁻¹ ≤ 1 + log X := by
  simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log X hX

/-- If `loss p ≤ A / p` on a finite set of positive integers at most `X`, their
logarithmically weighted losses have a harmonic bound. -/
lemma sum_mul_log_le_of_le_div (U : Finset ℕ) (loss : ℕ → ℝ) (X : ℝ) (hX : 1 ≤ X)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ p ∈ U, 0 < p ∧ (p : ℝ) ≤ X ∧ loss p ≤ A / p) :
    ∑ p ∈ U, loss p * log p ≤ A * log X * (1 + log X) := by
  have hlog : 0 ≤ log X := log_nonneg hX
  have h_sub : U ⊆ Icc 1 ⌊X⌋₊ := fun p hp ↦
    mem_Icc.2 ⟨(h p hp).1, Nat.le_floor (h p hp).2.1⟩
  calc ∑ p ∈ U, loss p * log p
    _ ≤ ∑ p ∈ U, A * log X * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp ↦ ?_
      have h_p : (0 : ℝ) < p := Nat.cast_pos.2 (h p hp).1
      have h_log := log_le_log h_p (h p hp).2.1
      calc
        _ ≤ (A / p) * log p := mul_le_mul_of_nonneg_right (h p hp).2.2 (log_natCast_nonneg _)
        _ ≤ (A / p) * log X := by gcongr
        _ = _ := by ring
    _ ≤ ∑ p ∈ Icc 1 ⌊X⌋₊, A * log X * (p : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ ↦ by positivity
    _ = A * log X * ∑ p ∈ Icc 1 ⌊X⌋₊, (p : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ _ := by gcongr; exact sum_inv_Icc_floor_le X hX

/-- When each integer is `m c - 1` or `m c + 1`, with `m ≤ 2 p / c`, a bound
`A * m / p` costs at most `2 A / c` per slot. Each positive `c` has two slots. -/
lemma sum_mul_log_le_of_two_congruence_classes
    (U : Finset ℕ) (loss : ℕ → ℝ) (m : ℕ) (X : ℝ) (hX : 1 ≤ X)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p ∈ U, 0 < p ∧ (p : ℝ) ≤ X ∧ loss p ≤ A * m / p)
    (h_slots : ∀ p ∈ U, ∃ c : ℕ, 0 < c ∧ c ≤ p ∧ m ≤ 2 * p / c ∧
      (m * c - 1 = p ∨ m * c + 1 = p)) :
    ∑ p ∈ U, loss p * log p ≤ 4 * A * log X * (1 + log X) := by
  classical
  let T : ℝ := 2 * A * log X
  let J : Finset (ℕ × Bool) := Icc 1 ⌊X⌋₊ ×ˢ univ
  let served (u : ℕ × Bool) : ℕ := if u.2 then m * u.1 + 1 else m * u.1 - 1
  have hlog : 0 ≤ log X := log_nonneg hX
  have hT : 0 ≤ T := by positivity
  have h_term (p : ℕ) (hp : p ∈ U) :
      loss p * log p ≤ ∑ u ∈ J with served u = p, T / u.1 := by
    obtain ⟨h_pos, h_cut, h_local⟩ := h p hp
    obtain ⟨c, hc_pos, hc_le, h_factor, h_slot⟩ := h_slots p hp
    have h_p : (0 : ℝ) < p := Nat.cast_pos.2 h_pos
    have h_log := log_le_log h_p h_cut
    have h_c : c ∈ Icc 1 ⌊X⌋₊ := mem_Icc.2 ⟨hc_pos, hc_le.trans (Nat.le_floor h_cut)⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, served (c, b) = p := by
      rcases h_slot with h | h
      · exact ⟨false, by simpa [served] using h⟩
      · exact ⟨true, by simpa [served] using h⟩
    have h_fc : (m : ℝ) ≤ 2 * p / c := calc
      _ ≤ (↑(2 * p / c) : ℝ) := Nat.cast_le.2 h_factor
      _ ≤ (↑(2 * p) : ℝ) / c := Nat.cast_div_le
      _ = _ := by push_cast; ring
    calc loss p * log p
      _ ≤ (A * m / p) * log X :=
        (mul_le_mul_of_nonneg_right h_local (log_natCast_nonneg _)).trans (by gcongr)
      _ ≤ (A * (2 * p / c) / p) * log X := by gcongr
      _ = T / c := by unfold T; field_simp
      _ ≤ _ := single_le_sum (f := fun u : ℕ × Bool ↦ T / u.1) (a := (c, b))
        (fun u _ ↦ div_nonneg hT (Nat.cast_nonneg u.1)) (by simp [J, h_c, hb])
  calc ∑ p ∈ U, loss p * log p
    _ ≤ ∑ u ∈ J, T / u.1 := by
      grw [sum_le_sum h_term, sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (2 * ∑ c ∈ Icc 1 ⌊X⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (2 * (1 + log X)) := by gcongr; exact sum_inv_Icc_floor_le X hX
    _ = _ := by unfold T; ring

end Analysis

end
