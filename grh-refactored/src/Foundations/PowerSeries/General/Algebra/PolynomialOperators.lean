module

public import Foundations.LinearAlgebra.Base

/-! # Polynomial pairings, substitutions and indexed matrix sizes -/

open MatrixAlgebra

@[expose] public section

namespace FormalSeries

variable {Φ : Type} (n : Φ → Type) [∀ τ : Φ, Fintype (n τ)] (τ : Φ)

/-- The number of elements of the finite row type n_τ at the place τ. -/
abbrev rankAt : ℕ := Fintype.card (n τ)

end FormalSeries

noncomputable section

namespace FormalSeries

open MvPolynomial Module Finset Matrix Nat Sigma Finsupp Fintype Function

variable {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ] [DecidableEq σ]

/-- For an m×σ matrix z over R, the R-algebra map from polynomials in variables indexed by σ to
those indexed by m sending X_b to ∑_t z_{tb} X_t. -/
def linSubst : MvPolynomial σ R →ₐ[R] MvPolynomial m R := aeval fun s ↦ ∑ t : m, z t s • X t

end FormalSeries

end

noncomputable section

namespace FormalSeries

open MvPolynomial Module Finset Matrix Nat Sigma Finsupp Fintype Function

variable {σ : Type} (R : Type) [CommRing R]

/-- The bilinear pairing of a polynomial P with a formal power series F giving P(∂)F(0), the sum
over exponents d of d! times both d-th coefficients. -/
def jet : MvPolynomial σ R →ₗ[R] MvPowerSeries σ R →ₗ[R] R :=
  (basisMonomials σ R).constr ℕ fun d ↦ (d.prod fun _ j ↦ j !) • MvPowerSeries.coeff d

end FormalSeries

end
