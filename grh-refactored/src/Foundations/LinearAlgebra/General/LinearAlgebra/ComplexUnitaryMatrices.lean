module

public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Complex unitary matrices and their topology

The exponential maps the unitary Lie algebra into the unitary group. The closed matrix
embedding gives a test for continuity.
-/

open Analysis MatrixAlgebra

@[expose] public section

noncomputable section

namespace MatrixAlgebra

open Matrix IsHermitianInvolution Topology

section

open Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]

/-- For `X` with `Xᴴ * J + J * X = 0`, the matrix exponential of `X` as an element of the group
`U(J)`. -/
@[simps! coe_val]
def expU {J : Matrix n n ℂ} (X : unitaryLie J) : U J where
  val := X.1.isUnit_exp.unit
  property := by
    -- Exponentiate the relation `J * X = -Xᴴ * J`.
    have h_semiconj : SemiconjBy J X.1 (-X.1ᴴ) :=
      (eq_neg_of_add_eq_zero_right X.2).trans (neg_mul X.1ᴴ J).symm
    -- `using!`: the two sides differ in the topology instance under which `exp` is taken.
    simpa [U, ← exp_conjTranspose] using! h_semiconj.exp_neg_mul_mul_exp_eq_self

variable (ε : n → ℤˣ)

/-- The subgroup U(diag ε)∩U(n) of U(diag ε), consisting of the elements that are unitary
matrices. -/
def maxCompactU : Subgroup (U (signMatrix ε)) := (U 1).subgroupOf (U (signMatrix ε))

instance : CompactSpace (maxCompactU ε) :=
  ((isClosed_U _).isClosedEmbedding_subtypeVal.restrictPreimage _).compactSpace (Y := U 1)

/-- For signs ε, the continuous linear map that keeps the entries (i, j) of a matrix with ε_i=ε_j
and puts zero elsewhere. -/
def blockDiagPart : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := entryMask fun i j ↦ ε i = ε j

variable {ε} in
/-- With `J = signMatrix ε`, the diagonal matrix with entries `ε i`, the block diagonal part of `x`,
that is the matrix of the entries `x i j` with `ε i = ε j`, is `(x + J * x * J) / 2`. -/
theorem blockDiagPart_eq (x : Matrix n n ℂ) :
    blockDiagPart ε x = (2⁻¹ : ℂ) • (x + signMatrix ε * x * signMatrix ε) := by
  -- entrywise: `(1 + ε i * ε j) / 2` is `1` if `ε i = ε j` and `0` otherwise
  ext i j
  have h_entry : (signMatrix ε * x * signMatrix ε) i j = (ε i : ℤ) * (ε j : ℤ) * x i j := by
    simp [signMatrix, mul_right_comm]
  rw [Matrix.smul_apply, Matrix.add_apply, h_entry]
  obtain hi | hi := Int.units_eq_one_or (ε i) <;> obtain hj | hj := Int.units_eq_one_or (ε j) <;>
    simp [blockDiagPart, hi, hj, ← two_mul]

end

variable {n : Type _} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} [IsHermitianInvolution J]

/-- For a hermitian involution J, a map to U(J) is continuous if and only if it is continuous as a
map to matrices. -/
theorem continuous_U_iff_matrix {X : Type*} [TopologicalSpace X] {f : X → U J} :
    Continuous f ↔ Continuous fun x : X ↦ (f x : Matrix n n ℂ) :=
  isClosedEmbedding_U.continuous_iff

end MatrixAlgebra
