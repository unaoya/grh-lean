module

public import Foundations.PowerSeries.General.Algebra.MultivariatePolynomials

/-!
# Determinants with distinct monomial terms

Distinct powers of labelled variables give a nonzero monomial determinant.
-/

open FormalSeries MatrixAlgebra

@[expose] public section

namespace FormalSeries

open MvPolynomial Matrix Finset Finsupp Fintype

/-- Let the variable `v u b` determine `b`, and let the exponents `e u` be positive and distinct.
The determinant of the matrix of the powers `X (v u b) ^ e u` is a signed sum of distinct
monomials, so it is not zero. -/
lemma det_X_pow_ne_zero {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Nontrivial R] {v : ι → ι → σ} (hv_index : ∀ u u' b b' : ι, v u b = v u' b' → b = b')
    {e : ι → ℕ} (he_inj : Function.Injective e) (he_pos : ∀ u : ι, e u ≠ 0) :
    (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det ≠ 0 := by
  classical
  -- `d π` is the exponent of the monomial of the permutation `π`.
  let d (π : Equiv.Perm ι) : σ →₀ ℕ := ∑ b : ι, Finsupp.single (v (π b) b) (e (π b))
  have d_apply (π : Equiv.Perm ι) (b : ι) :
      d π (v b b) = if v (π b) b = v b b then e (π b) else 0 := by
    simp only [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_single b (fun b' _ hb' ↦ ite_eq_right (mt (hv_index (π b') b b' b) hb'))
      (by simp)
  have h_distinct (π : Equiv.Perm ι) (hπ : d π = d 1) : π = 1 := by
    ext b
    have h_exponent : (if v (π b) b = v b b then e (π b) else 0) = e b := by
      simpa [d_apply] using DFunLike.congr_fun hπ (v b b)
    grind [he_inj.eq_iff]
  have h_coeff : (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det.coeff (d 1) = 1 := by
    have h_expand : (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det =
        ∑ π : Equiv.Perm ι, π.sign • monomial (d π) 1 := by
      simp [det_apply, d, X_pow_eq_monomial, monomial_sum_one]
    rw [h_expand, coeff_sum, Finset.sum_eq_single 1 (fun π _ hπ ↦ by
      simp [coeff_monomial, mt (h_distinct π) hπ]) (by simp)]
    simp
  exact fun h_zero ↦ by simp [h_zero] at h_coeff

end FormalSeries

end
