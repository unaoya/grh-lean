module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Pi

/-!
# Monomials of fixed degree and polynomials from their coefficients

Exponent vectors of fixed degree can be indexed by a finite type. A family of such vectors gives
the exponent vector in grouped variables used to turn a coefficient function into a polynomial.
-/

@[expose] public section

noncomputable section

open Finset Finsupp MvPolynomial

namespace SchurModule

variable {σ R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (a : ℕ)

variable (σ) in
/-- The exponents of the monomials of degree `a` in variables indexed by `σ`. -/
abbrev Monomials : Type := ↥((univ : Finset σ).finsuppAntidiag a)

variable {a} (α : Monomials σ a)

lemma Monomials.degree_eq : α.val.degree = a := by
  simpa [degree_eq_sum] using (mem_finsuppAntidiag.mp α.property).left

variable {S : Type _} [Fintype S] [DecidableEq S]

/-- For a family `β` of degree-`a` exponent vectors indexed by `S`, the single exponent vector on
the variables `(b, s)` whose value is `β_s(b)`. -/
def exponentOf : (S → Monomials σ a) ↪ σ × S →₀ ℕ where
  toFun β := equivFunOnFinite.symm fun x ↦ (β x.2).1 x.1
  inj' :=
    id fun β β' h ↦ by
      ext s t
      exact DFunLike.congr_fun h (t, s)

/-- For a coefficient function F on families β of degree-a exponents, the polynomial ∑_β F(β)
x^β in the variables (b,s). -/
def polyOfCoeffs : ((S → Monomials σ a) → R) →ₗ[R] MvPolynomial (σ × S) R :=
  ∑ β : S → Monomials σ a, monomial (R := R) (exponentOf β) ∘ₗ LinearMap.proj β

end SchurModule
