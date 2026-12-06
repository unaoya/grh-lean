module

public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
public import MainProof.Data.GridTriangleCharacters
public import MainProof.Data.StandardGridTriangles

/-!
# The triangle of lifts on the standard data

The chosen spaces, levels and critical pairs give the weighted triangle of lifts.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume GoodTwists

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows

open GoodTwists
open Exchange
open PoincareMap

noncomputable section

namespace AdmissibleData

open Exchange

/-- There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following
properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders
`triangleGLCard` as weights and the embeddings at `(i, 0)` of the forms at
`(0, 0)` fixed by the base level, they form a triangle `IsTriangle` of size `D.m`: each square
commutes up to a constant, on the copies of the base forms the first lift is adjoint to the first
descent, and their composite maps the copy in row `i` injectively to that in row `i + 1`. For
`z = false` the squares satisfy `HasSquareModuli`: their commutation constants have the moduli
`quotientRatio` and their adjoint constants have modulus `1`, both with exponent `t ^ 2` in
`HasAbsUpToNormPower`.
The two standard grid theorems supply these conclusions. -/
theorem exists_isTriangle {P : Parameters} (D : AdmissibleData P) (z : Bool) :
    ∃ d : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → ∀ i n : ℕ, D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n,
      IsTriangle D.m (D.triangleGLCard z) (D.triangleLift z) d
        (fun i ↦ (D.triangleRowIsometry z i).toLinearIsometry.comp (D.triangleBase z).subtypeₗᵢ) ∧
      (z = false →
        HasSquareModuli D.m (D.triangleGLCard z)
          (fun c (b : Multiplicative ℤ × (ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℝ)) ↦
            ClassField.HasAbsUpToNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) c b.2 b.1.toAdd)
          (fun i k ↦ (Multiplicative.ofAdd ((D.t : ℤ) ^ 2), ThetaLift.quotientRatio (ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap) {w : FinPlace D.E | D.IsChosen w} D.t i k))
          (Multiplicative.ofAdd ((D.t : ℤ) ^ 2), 1) (D.triangleLift z) d) := by
  cases z
  · obtain ⟨d, h_triangle, h_moduli⟩ := D.exists_isTriangle_and_hasSquareModuli_standard
    exact ⟨d, h_triangle, fun _ ↦ h_moduli⟩
  · obtain ⟨d, h_triangle⟩ := D.exists_isTriangle_standard true
    exact ⟨d, h_triangle, fun h ↦ Bool.noConfusion h⟩

end AdmissibleData

end
