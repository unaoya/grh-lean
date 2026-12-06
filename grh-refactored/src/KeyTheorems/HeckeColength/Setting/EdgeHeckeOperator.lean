module

public import KeyTheorems.HeckeColength.Setting.EdgeCoordinates
public import KeyTheorems.HeckeColength.Setting.TwistingData
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Hecke operator on edge coordinates

The operator sums the contributions of incident edges in the chosen coordinates.

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section



noncomputable section

namespace HeckeColength

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O) [IsDomain O] [ValuationRing O] [CharZero O]

section Operator

variable {r : ℕ} {X H I : Type*} [Fintype (ParahoricCosets W k r)] [Fintype H] [DecidableEq H]
  [Fintype I]

omit [IsDomain O] [ValuationRing O] [CharZero O]

/-- The diagonal matrix that multiplies the coefficient of a monomial by `p ^ depth`. -/
abbrev depthPower (k n r : ℕ) : Matrix (Exponents N k n) (Exponents N k n) O :=
  diagonal fun β : Exponents N k n ↦ (T.p : O) ^ T.depth k n r β

/-- The edge Hecke operator on functions `F : X → O ^ I`, in coordinates. Here `J` identifies `I`
with (exponents) × `H`, and the values of `F` are coefficients in the basis `(n! ^ N / β!) z ^ β`,
in which the substitution `h ↦ h ∘ g` has the matrix `ρ(g)ᵀ`, `ρ = T.letterRep n`. The value at `x`
is the sum over the edges `e = (x, b)` into `x` of the matrix `(ρ(originBasisChange e) p ^ depth
ρ(terminusBasisChange b))ᵀ ⊗ transition e` applied to `F (origin e)`. In terms of forms this is
`p ^ (N n / 2)` times the sum of the values at the origins of the edges, each carried to `x` by the
element `δ` of its edge. -/
def edgeHeckeOperator (n : ℕ) (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) :
    End O (X → I → O) :=
  LinearMap.pi fun x : X ↦ ∑ b : ParahoricCosets W k r,
    (((T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
        T.letterRep n (𝓔.terminusBasisChange b))ᵀ ⊗ₖ
      (𝓔.transition (x, b)).val).submatrix J J).mulVecLin ∘ₗ LinearMap.proj (𝓔.origin (x, b))

/-- The edge Hecke operator entry by entry: at `x`, `i` it is the sum over `b`, `j` of
`𝓔.transition (x, b)` at `(J i).2`, `(J j).2`, times the `((J j).1, (J i).1)` entry of the matrix
product, times `F (𝓔.origin (x, b)) j`. -/
lemma edgeHeckeOperator_apply (n : ℕ) (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates W O k r X H) (F : X → I → O) :
    T.edgeHeckeOperator n J 𝓔 F = fun (x : X) (i : I) ↦ ∑ b : ParahoricCosets W k r, ∑ j : I,
      𝓔.transition (x, b) (J i).2 (J j).2 *
        (T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
          T.letterRep n (𝓔.terminusBasisChange b)) (J j).1 (J i).1 * F (𝓔.origin (x, b)) j := by
  ext x i
  -- `-transpose_mul` keeps the product of the three matrices under one transpose.
  simp [edgeHeckeOperator, mul_comm (𝓔.transition _ _ _), -transpose_mul, mulVec, dotProduct]

end Operator

end ValuationRing

end FrobeniusCycle

end HeckeColength

end
