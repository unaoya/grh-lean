module

public import Foundations.PowerSeries.General.Algebra.PolynomialOperators
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings

/-! # Two-sided substitution in polynomials in matrix entries -/

open Analysis FormalSeries MatrixAlgebra

@[expose] public section


namespace SchurModule.Rows

open Matrix MvPolynomial

variable {Φ N L : Type} [Fintype N] [Fintype L]

/-- The substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the entries of `N × L`
matrices `x_τ`. -/
noncomputable abbrev twoSidedSubst (c : Φ → Matrix N N ℂ) (g : Φ → Matrix L L ℂ) :
    MvPolynomial (Φ × N × L) ℂ →ₐ[ℂ] MvPolynomial (Φ × N × L) ℂ :=
  aeval (R := ℂ) fun ((τ, a, b) : Φ × N × L) ↦
    ∑ i : N, ∑ j : L, (c τ i a * g τ b j) • X (R := ℂ) (τ, i, j)

end SchurModule.Rows
