module

public import Foundations.PowerSeries.General.Algebra.PolynomialOperators

/-!
# The Fock pairing and changes of coefficients

The jet pairing on power series gives a bilinear pairing of polynomials. The coefficient
formula and commutation with coefficient maps are recorded here.
-/

open FormalSeries MatrixAlgebra

@[expose] public section

noncomputable section

namespace FormalSeries

open Finset Finsupp Matrix Module MvPolynomial Nat

variable {σ : Type} (R : Type) [CommRing R]

/-- The bilinear form on polynomials ⟨P,Q⟩ = P(∂)Q(0), for which monomials are orthogonal and
⟨x^d,x^d⟩ = d!. -/
def fockPairing : LinearMap.BilinForm R (MvPolynomial σ R) :=
  (jet R).compl₂ (coeToMvPowerSeries.algHom R).toLinearMap

variable {R} (f : MvPolynomial σ R) (F : MvPowerSeries σ R)

/-- For a polynomial `f` and a power series `F`, the pairing `jet R f F`, that is `f(∂) F (0)`, is
the sum of `f.coeff d * d! * F.coeff d` over the monomials `d` of `f`, where `d!` is the product of
the factorials of the exponents. -/
lemma jet_eq_sum :
    jet R f F = ∑ d ∈ f.support, f.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff d := by
  simp [jet, Basis.constr_apply]
  -- Both sides are the same sum; the factors of each term are in a different order.
  ac_rfl

section JetMonomials

variable (α : σ →₀ ℕ) (a : R) (i : σ)

attribute [local simp↓ low] jet_eq_sum

/-- The pairing of the monomial `a * X ^ α` with the power series `F` is `a * α! * F.coeff α`,
where `α!` is the product of the factorials of the exponents. -/
lemma jet_monomial :
    jet R (monomial α a) F = a * (α.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff α := by
  classical
  aesop

/-- Raising the exponent at `i` by one multiplies `d!` by `d i + 1`. -/
private lemma prod_factorial_add_single (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).prod fun (_k : σ) (j : ℕ) ↦ (j ! : R)) =
      ((d i : R) + 1) * d.prod fun (_k : σ) (j : ℕ) ↦ (j ! : R) := by
  rw [← mul_prod_erase' (d + Finsupp.single i 1) i _ (by simp), ← mul_prod_erase' d i _ (by simp),
    Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.add_apply, Finsupp.single_eq_same,
    factorial_succ]
  push_cast
  ring

/-- For the pairing `jet R f F = f(∂) F (0)` of a polynomial with a power series, multiplication of
`f` by `X i` is adjoint to the derivative of `F` in `X i`. -/
@[local simp↓]
lemma jet_mul_X : jet R (f * X i) F = jet R f (F.pderiv i) := by
  -- The monomials of `f * X i` are those of `f` shifted by `X i`; compare term by term.
  rw [jet_eq_sum, jet_eq_sum, support_mul_X, sum_map]
  refine sum_congr rfl fun x _ ↦ ?_
  -- At the exponent `x + single i 1`: `(x i + 1)! = (x i + 1) * (x i)!` matches the derivative.
  rw [addRightEmbedding_apply, coeff_mul_X, prod_factorial_add_single, F.coeff_pderiv]
  ring

end JetMonomials

variable {R' : Type} [CommRing R'] [Fintype σ] (ψ : R →+* R') (A : Matrix σ σ R)

lemma map_linSubst :
    MvPolynomial.map ψ (linSubst A f) = linSubst (A.map ψ) (MvPolynomial.map ψ f) := by
  simp [linSubst, map_bind₁, ← C_mul']

end FormalSeries
