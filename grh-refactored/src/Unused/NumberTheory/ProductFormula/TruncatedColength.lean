module

public import NumberTheory.ProductFormula.TruncatedColength
public import Foundations.LinearAlgebra.Colength
import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
import Mathlib.Algebra.Divisibility.Prod

section TruncatedColength

open MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open scoped NNReal Pointwise

namespace Matrix

open Finset Function Submodule

variable {O I J K : Type*} [CommRing O] [Fintype I] [DecidableEq I] [Fintype J]

/-- The additive colength is the sum of the truncated valuations of the elementary divisors.
A diagonal entry of valuation norm zero contributes the full precision `m`. -/
lemma truncatedColength_eq_sum_of_smith (p : ℕ) (hp : 1 < p) (v : Valuation O ℝ≥0)
    (h_integral : ∀ z : O, v z ≤ 1) (hv : v (p : O) = (p : ℝ≥0)⁻¹)
    (U V : GL I O) (d : I → O) (m : ℕ) :
    truncatedColength p v (U.val * diagonal d * V.val) ((p : O) ^ m) =
      ∑ i, if v (d i) = 0 then (m : ℝ) else
        min (-Real.log (v (d i) : ℝ) / Real.log p) m := by
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let a : ℝ := ((p : ℝ) ^ m)⁻¹
  have ha : 0 < a := inv_pos.2 (pow_pos (zero_lt_one.trans hp_real) _)
  have h_log : 0 < Real.log (p : ℝ) := Real.log_pos hp_real
  have h_a : (v ((p : O) ^ m) : ℝ) = a := by simp [map_pow, hv, inv_pow, a]
  have h_a_log : -Real.log a / Real.log p = (m : ℝ) := by
    simp [a, Real.log_pow, h_log.ne']
  simp only [truncatedColength, truncatedMinorNorm_eq_of_smith v h_integral, NNReal.coe_prod,
    NNReal.coe_max, h_a]
  rw [Real.log_prod (fun i _ ↦ (ha.trans_le (le_max_right _ _)).ne'), ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h_zero : v (d i) = 0
  · simp [h_zero, ha.le, h_a_log]
  simp only [h_zero, ite_false]
  by_cases h_le : (v (d i) : ℝ) ≤ a
  · rw [max_eq_right h_le, h_a_log, min_eq_right]
    calc (m : ℝ) = -Real.log a / Real.log p := h_a_log.symm
      _ ≤ -Real.log (v (d i) : ℝ) / Real.log p :=
        div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by exact_mod_cast pos_of_ne_zero h_zero)
          h_le)) h_log.le
  · rw [max_eq_left (le_of_not_ge h_le), min_eq_left]
    calc -Real.log (v (d i) : ℝ) / Real.log p ≤ -Real.log a / Real.log p :=
          div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ha (le_of_not_ge h_le))) h_log.le
      _ = (m : ℝ) := h_a_log

/-- Bijective row and column changes do not change the largest maximal minor. -/
lemma valuedMaximalMinorNorm_submatrix_equiv {I' J' : Type*} [Fintype I'] [DecidableEq I'] [Fintype J']
    (v : Valuation O ℝ≥0) (A : Matrix I J O) (e : I' ≃ I) (f : J' ≃ J) :
    valuedMaximalMinorNorm v (A.submatrix e f) = valuedMaximalMinorNorm v A := by
  have h_minor (g : I' → J') :
      ((A.submatrix e f).submatrix id g).det =
        (A.submatrix id (f ∘ g ∘ e.symm)).det := by
    rw [← det_submatrix_equiv_self e (A.submatrix id (f ∘ g ∘ e.symm))]
    congr 1
    ext i j
    simp
  classical
  unfold valuedMaximalMinorNorm
  apply le_antisymm
  · refine Finset.sup_le fun g _ ↦ ?_
    rw [h_minor]
    exact Finset.le_sup (f := fun q : I → J ↦ v (A.submatrix id q).det)
      (mem_univ (f ∘ g ∘ e.symm))
  · refine Finset.sup_le fun g _ ↦ ?_
    have h := Finset.le_sup (f := fun q : I' → J' ↦ v ((A.submatrix e f).submatrix id q).det)
      (mem_univ (f.symm ∘ g ∘ e))
    rw [h_minor] at h
    have h_eq : f ∘ (f.symm ∘ g ∘ e) ∘ e.symm = g := by
      funext i
      simp
    rwa [h_eq] at h

/-- The natural coordinates of the row and column spaces may be renamed together. -/
lemma truncatedColength_submatrix_equiv {I' : Type*} [Fintype I'] [DecidableEq I']
    (p : ℕ) (v : Valuation O ℝ≥0) (A : Matrix I I O) (a : O) (e : I' ≃ I) :
    truncatedColength p v (A.submatrix e e) a = truncatedColength p v A a := by
  have h : fromCols (A.submatrix e e) (a • (1 : Matrix I' I' O)) =
      (fromCols A (a • (1 : Matrix I I O))).submatrix e (Equiv.sumCongr e e) := by
    ext i (j | j) <;> simp [Matrix.one_apply, e.injective.eq_iff]
  simp only [truncatedColength, truncatedMinorNorm, h, valuedMaximalMinorNorm_submatrix_equiv]

end Matrix

end
end

end TruncatedColength
