module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Scaling the variables of homogeneous polynomials

For a complex polynomial `Q`, replacing each variable `X i` by `t • X i` multiplies
the coefficient of a monomial of degree `m.degree` by `t ^ m.degree`.

## Main definitions and results

* `ThetaLift.isHomogeneous_iff_aeval_smul_X` characterizes homogeneity of degree `d`
  by the identity `Q.aeval (fun i ↦ t • X i) = t ^ d • Q` for every nonzero `t`.

Notions from other files:

* `MvPolynomial.IsHomogeneous d` says that every monomial in the support has total degree `d`.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace ThetaLift

open Finset MvPolynomial

/-- Scaling the variables of a complex polynomial by `t` scales the coefficient of a monomial
by `t` to the power of its degree. -/
private lemma coeff_aeval_smul_X {σ : Type*} (Q : MvPolynomial σ ℂ) (t : ℂ) (m : σ →₀ ℕ) :
    (Q.aeval fun x : σ ↦ t • X x : MvPolynomial σ ℂ).coeff m = t ^ m.degree * Q.coeff m := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u r =>
    have h_mon : (monomial u r).aeval (fun x ↦ t • X x) = t ^ u.degree • monomial u r := by
      rw [aeval_monomial, monomial_eq]
      simp [Finsupp.prod, smul_pow, prod_smul, prod_pow_eq_pow_sum, Finsupp.degree_apply,
        -prod_X_pow_eq_monomial]
    classical
    rw [h_mon]
    by_cases h : u = m <;> simp [h]
  | add p q hp hq => simp [hp, hq, mul_add, -aeval_eq_bind₁]

/-- A complex polynomial is homogeneous of degree `d` exactly when multiplying the variables by
any `t ≠ 0` multiplies it by `t ^ d`. -/
lemma isHomogeneous_iff_aeval_smul_X {σ : Type*} {Q : MvPolynomial σ ℂ} {d : ℕ} :
    Q.IsHomogeneous d ↔ ∀ t : ℂ, t ≠ 0 → Q.aeval (fun x : σ ↦ t • X x) = t ^ d • Q := by
  refine ⟨fun hQ t _ ↦ ?_, fun hQ m hm ↦ ?_⟩
  · ext m
    rw [coeff_aeval_smul_X, coeff_smul, smul_eq_mul]
    by_cases h : m.degree = d
    · rw [h]
    · simp [hQ.coeff_eq_zero h]
  · -- Compare the coefficients at `m` for `t = 2`.
    have h_pow : (2 : ℂ) ^ m.degree = 2 ^ d := mul_right_cancel₀ hm <| by
      rw [← coeff_aeval_smul_X, hQ 2 two_ne_zero, coeff_smul, smul_eq_mul]
    rw [Finsupp.degree_eq_weight_one] at h_pow
    exact Nat.pow_right_injective le_rfl (mod_cast h_pow)

end ThetaLift
