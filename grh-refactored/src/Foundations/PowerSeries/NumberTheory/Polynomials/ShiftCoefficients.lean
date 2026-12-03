module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Translation of a polynomial coefficient variable
-/

@[expose] public section

namespace FormalSeries

open MvPolynomial

variable {R : Type} [CommRing R]

/-- The substitution `t ↦ t + x` in the coefficients. -/
noncomputable def shiftCoeff (σ : Type*) (x : R) :
    MvPolynomial σ (MvPolynomial Unit R) →ₐ[R] MvPolynomial σ (MvPolynomial Unit R) :=
  mapAlgHom (((uniqueAlgEquiv R Unit).arrowCongr (uniqueAlgEquiv R Unit)).symm
    (Polynomial.taylorAlgHom x))

end FormalSeries
