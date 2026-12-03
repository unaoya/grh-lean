module

public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries

/-! # Valuations of products of factorials -/

open FormalSeries MatrixAlgebra NumberFields

@[expose] public section

namespace MatrixAlgebra

open Finset Fintype

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]

/-- Legendre's bound for a multi-index `d`, of degree `l = d.degree`: the valuation of `∏ (d x)!`
is at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. -/
lemma norm_prod_factorial_le (d : σ →₀ ℕ) :
    ‖d.prod fun (_ : σ) (k : ℕ) ↦ (k.factorial : ℂ_[p])‖ ≤
      p ^ (card σ * (p.log d.degree + 1) - d.degree / (p - 1) : ℝ) := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have h_legendre (x : σ) :
      (d x / (p - 1) - padicValNat p (d x).factorial : ℝ) ≤ p.log d.degree + 1 := by
    have h_mem : (d x / (p - 1) - (p.log d.degree + 1 : ℕ) : ℝ) ≤ padicValNat p (d x).factorial :=
      (padicValNat_factorial_mem_Icc
        ((d.le_degree x).trans_lt (p.lt_pow_succ_log_self hp _))).1
    push_cast at h_mem
    linarith
  have h_sum : ∑ x, (d x / (p - 1) - padicValNat p (d x).factorial : ℝ) ≤
      card σ • (p.log d.degree + 1 : ℝ) := sum_le_card_nsmul univ _ _ fun x _ ↦ h_legendre x
  rw [sum_sub_distrib, ← sum_div, ← Nat.cast_sum, ← d.degree_eq_sum, nsmul_eq_mul] at h_sum
  calc
    _ = ∏ x, (p : ℝ)⁻¹ ^ padicValNat p (d x).factorial := by
      rw [d.prod_fintype _ (by simp), norm_prod]
      exact prod_congr rfl fun x _ ↦ norm_natCast_eq_inv_pow_padicValNat (d x).factorial_ne_zero
    _ = (p : ℝ) ^ (-∑ x, (padicValNat p (d x).factorial : ℝ)) := by
      rw [← Nat.cast_sum, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow,
        prod_pow_eq_pow_sum]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (mod_cast hp.le) (by linarith)

end MatrixAlgebra
