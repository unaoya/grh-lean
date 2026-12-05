module

public import NumberTheory.NumberFields.General.NumberTheory.GaussValuation

import Mathlib.Tactic.Ring

/-!
# Valuations under congruence in the p-adic algebraic closure

## Relation to the literature

Source: variant of known. The comparison uses the ultrametric norm of a sum of terms of distinct
norms and divisibility of `a ^ n - 1` by `a - 1`. The statements are for `ellVal` on the entire
algebraic closure, where it is truncated at zero.
-/

@[expose] public section

namespace NumberFields

open NumberFields.Selmer
open scoped ENNReal

variable {p : ℕ} [ThePrime p] {a b c : PadicAlgCl p} {M : ℝ≥0∞}

/-- The ultrametric inequality for the valuation `v = ellVal` of `ℚ̄_p`. -/
lemma le_ellVal_add (ha : M ≤ ellVal a) (hb : M ≤ ellVal b) : M ≤ ellVal (a + b) := by
  obtain h | h := le_max_iff.1 (IsUltrametricDist.norm_add_le_max a b)
  · exact ha.trans (ellVal_le_ellVal h)
  · exact hb.trans (ellVal_le_ellVal h)

/-- A perturbation of larger valuation preserves the valuation of the term. -/
lemma ellVal_eq_of_lt_ellVal_sub (h_lt : ellVal b < ellVal (a - b)) : ellVal a = ellVal b := by
  have h_norm : ‖a - b‖ < ‖b‖ := lt_of_not_ge fun h_le ↦ h_lt.not_ge (ellVal_le_ellVal h_le)
  refine ellVal_congr_norm ?_
  simpa [max_eq_right h_norm.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_norm.ne

/-- For units `a` and `b`, the differences `a⁻¹ - b⁻¹` and `a - b` have the same valuation. -/
lemma ellVal_inv_sub_inv (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ellVal (a⁻¹ - b⁻¹) = ellVal (a - b) := by
  refine ellVal_congr_norm ?_
  rw [inv_sub_inv (norm_ne_zero_iff.1 (by simp [ha])) (norm_ne_zero_iff.1 (by simp [hb])),
    norm_div, norm_mul, ha, hb, mul_one, div_one, norm_sub_rev]

/-- For a unit `a`, the valuation of `a ^ k - 1` is at least that of `a - 1`, for every integer
`k`. -/
lemma ellVal_sub_one_le_ellVal_zpow_sub_one (ha : ‖a‖ = 1) (k : ℤ) :
    ellVal (a - 1) ≤ ellVal (a ^ k - 1) := by
  have h_nat (n : ℕ) : ellVal (a - 1) ≤ ellVal (a ^ n - 1) := by
    simpa using dvd_iff_ellVal_le.1 (sub_one_dvd_pow_sub_one (⟨a, ha.le⟩ : intQpBar p) n)
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, k = n ∨ k = -n := k.eq_nat_or_neg
  · simpa using h_nat n
  · calc ellVal (a - 1) ≤ ellVal (a ^ n - 1) := h_nat n
      _ = ellVal (a ^ (-n : ℤ) - 1) := by
        simpa using (ellVal_inv_sub_inv (a := a ^ n) (by simp [ha]) norm_one).symm

/-- If `‖a‖ = 1`, and `a ≡ b` and `c ≡ 1` up to valuation `M > v(b - 1)`, where `v = ellVal`, then
`v(1 - a * c) = v(b - 1)`. -/
lemma ellVal_one_sub_mul_eq (ha : ‖a‖ = 1) (hab : M ≤ ellVal (a - b)) (hc : M ≤ ellVal (c - 1))
    (hb : ellVal (b - 1) < M) : ellVal (1 - a * c) = ellVal (b - 1) := by
  have h_congr : M ≤ ellVal (a * c - 1 - (b - 1)) := by
    have h_split : a * c - 1 - (b - 1) = a * (c - 1) + (a - b) := by ring
    rw [h_split]
    exact le_ellVal_add (hc.trans_eq (ellVal_congr_norm (by simp [ha]))) hab
  rw [ellVal_congr_norm (norm_sub_rev 1 (a * c)), ellVal_eq_of_lt_ellVal_sub (hb.trans_le h_congr)]

/-- Let `a`, `b` and `q` be `p`-adic units with `a ≡ b` and `q ≡ 1` up to valuation
`M > v(b - 1)`. Then `(1 - a q ^ k) (1 - a⁻¹ q ^ k)` has valuation at most `2 v(b - 1)`, since each
factor has the valuation of `b - 1`. -/
lemma ellVal_one_sub_mul_one_sub_inv_le {q : PadicAlgCl p} (k : ℤ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hq_norm : ‖q‖ = 1) (hab : M ≤ ellVal (a - b)) (hq : M ≤ ellVal (q - 1))
    (hM : ellVal (b - 1) < M) :
    ellVal ((1 - a * q ^ k) * (1 - a⁻¹ * q ^ k)) ≤ 2 * ellVal (b - 1) := by
  have hq_zpow : M ≤ ellVal (q ^ k - 1) :=
    hq.trans (ellVal_sub_one_le_ellVal_zpow_sub_one hq_norm k)
  have hab_inv : M ≤ ellVal (a⁻¹ - b⁻¹) := hab.trans (ellVal_inv_sub_inv ha hb).ge
  have hb_inv : ellVal (b⁻¹ - 1) = ellVal (b - 1) := by
    rw [← ellVal_inv_sub_inv hb norm_one, inv_one]
  calc ellVal ((1 - a * q ^ k) * (1 - a⁻¹ * q ^ k))
      ≤ ellVal (1 - a * q ^ k) + ellVal (1 - a⁻¹ * q ^ k) := ellVal_mul_le
    _ = ellVal (b - 1) + ellVal (b⁻¹ - 1) := by
        rw [ellVal_one_sub_mul_eq ha hab hq_zpow hM,
          ellVal_one_sub_mul_eq (by simp [ha]) hab_inv hq_zpow (hb_inv.trans_lt hM)]
    _ = 2 * ellVal (b - 1) := by rw [hb_inv, two_mul]

end NumberFields

end
