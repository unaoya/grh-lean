module

public import Foundations.PowerSeries.General.Algebra.HomogeneousMonomials
public import Foundations.PowerSeries.General.Algebra.FockPolynomialOperations
public import Mathlib.Algebra.Module.LinearMap.Polynomial

/-!
# Symmetric powers of matrices by polynomial substitution

In the basis of monomials of fixed degree, the matrix of linear substitution is the corresponding
symmetric power. Substitutions compose by matrix multiplication, and the symmetric power commutes
with change of coefficients.
-/

@[expose] public section

noncomputable section

open Finset Finsupp FormalSeries Matrix MvPolynomial

namespace SchurModule

variable {σ R : Type} [CommRing R] (f : MvPolynomial σ R) {R' : Type _} [CommRing R']
  [Fintype σ] [DecidableEq σ] (a : ℕ) (ψ : R →+* R') (A B : Matrix σ σ R)

omit [DecidableEq σ] in
/-- `linSubst A` substitutes for each variable the linear form of the matching row of `Aᵀ`. -/
lemma linSubst_eq_bind₁ : linSubst A = bind₁ Aᵀ.toMvPolynomial := by
  ext s : 1
  simp [linSubst, Matrix.toMvPolynomial, smul_eq_C_mul, C_mul_X_eq_monomial]

@[simp]
lemma linSubst_one : linSubst 1 f = f := by simp [linSubst_eq_bind₁]

omit [DecidableEq σ] in
lemma linSubst_mul : linSubst (A * B) f = linSubst A (linSubst B f) := by
  simp [linSubst_eq_bind₁, bind₁_bind₁, ← toMvPolynomial_mul]

variable {a f} (α : Monomials σ a)

lemma Monomials.isHomogeneous_linSubst : (linSubst A (monomial α 1)).IsHomogeneous a := by
  rw [linSubst_eq_bind₁, ← aeval_eq_bind₁]
  simpa only [one_mul] using
    (isHomogeneous_monomial (1 : R) α.degree_eq).aeval _ Aᵀ.toMvPolynomial_isHomogeneous

/-- A polynomial `f`, homogeneous of degree `a` in finitely many variables, is the sum of its terms
`f.coeff β • X ^ β` over the exponents `β` of degree `a`. -/
lemma sum_monomials_eq_of_isHomogeneous (hf : f.IsHomogeneous a) :
    ∑ β : Monomials σ a, f.coeff β • monomial β 1 = f := by
  ext d
  -- Only the term `β = d` contributes; if `d` has another degree, `f.coeff d = 0`.
  simpa [coeff_sum, eq_comm, sum_attach _ fun β ↦ ite _ (f.coeff β) 0, ← degree_eq_sum] using
    hf.coeff_eq_zero (d := d)

/-- The a-th symmetric power: the homomorphism sending a square matrix A to the matrix, in the
monomial basis, of `FormalSeries.linSubst` A on forms of degree a. -/
def symPowMatrix (a : ℕ) : Matrix σ σ R →* Matrix (Monomials σ a) (Monomials σ a) R where
  toFun A := of fun β α ↦ (linSubst A (monomial α.1 1)).coeff β.1
  map_one' := by simp [eq_comm, one_apply, ← ext_iff]
  map_mul' A B := by
    ext β α
    -- Expand `linSubst B (monomial α 1)` in the monomials of degree `a`, then apply `linSubst A`.
    show (linSubst (A * B) (monomial α.1 1)).coeff β.1 = _
    rw [linSubst_mul, ← sum_monomials_eq_of_isHomogeneous (α.isHomogeneous_linSubst B)]
    simp [mul_comm, Matrix.mul_apply]

lemma symPowMatrix_map : symPowMatrix a (A.map ψ) = (symPowMatrix a A).map ψ := by
  simp [symPowMatrix, ← coeff_map, map_linSubst, ← ext_iff]

end SchurModule
