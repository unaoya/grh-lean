module

public import Foundations.LinearAlgebra.Speed -- shake: keep

/-!
# Stacked determinants

The determinant of the matrix formed by stacking the rows of the exchange data.
-/

open MatrixAlgebra

@[expose] public section


noncomputable section

namespace SchurModule.Rows

open Matrix MvPolynomial

variable {Φ l n n' : Type} [Fintype l] [DecidableEq l] [Fintype n'] [DecidableEq n']

/-- The determinant of the square matrix formed by the columns `j` of the constant matrix `η` (rows
`l`) stacked over the matrix of variables `X (τ, a, b)` (rows `n'`), both with columns `n`. -/
def stackedDet (τ : Φ) (η : Matrix l n ℂ) (j : l ⊕ n' → n) : MvPolynomial (Φ × n' × n) ℂ :=
  (((η.map C).fromRows (of fun (a : n') (b : n) ↦ X (τ, a, b))).submatrix id j).det

end SchurModule.Rows

end
