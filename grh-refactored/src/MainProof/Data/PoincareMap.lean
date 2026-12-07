module

public import AutomorphicTheory.AutomorphicForm.General.LevelTrace
public import MainProof.Data.LiftTowerGrading
public import MainProof.Data.TargetParameter -- shake: keep
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.PrincipalForms
public import MainProof.Data.RowIndices
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import MainProof.Data.ChosenLevel
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import MainProof.Data.Parameters
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.Ranks

/-!
# The Poincaré map

The Poincaré map `𝒫 = D.poincareAt g t : 𝒜(X₀) → 𝒜(Y₀)` sends a source form `φ` to the form that
represents the Bessel period of `φ` in the Petersson inner product.

Notions from other files:
* `V.Form e`: the automorphic forms of archimedean type `e` on the adelic unitary group
  `G E s = GInf E s × Gf E n` of `V`; `V.quotMeasure` integrates over the quotient by the rational
  points, and `HasLevel z J` says that `z` is right invariant under `J ⊆ Gf E n`.
* `D.SourceForm` is the space `𝒜(X₀)` of algebraic forms on the definite unitary group of `X₀`,
  with values in a Weyl module and of level `D.levelX 0`. `D.PrincipalForm (D.spaceY 0)` is the
  space `𝒜(Y₀)` of forms on the group `G₀` of `Y₀` whose archimedean type is the discrete series of
  doubled parameter `D.paramW` and whose level is `J_M = D.chosenLevel`, the group of integral
  finite adelic points that reduce to `1` at every prime divisor of `D.piM`.
* `Y.besselGroup` is the adelic Bessel subgroup `R(𝔸)` of a grading `Y`, and `Y.besselMeasure`
  integrates over `[R] = R(F) \ R(𝔸)`. For `Y = D.gradingY 0` the group is written `R₀`.
* `Y.sourceFn t φ` is the function `𝒲_φ (u h) = ψ_U (u) · t (ρ (h_∞⁻¹) φ (h_f))` on `R(𝔸)`. Here
  `u` is unipotent, `h` lies in the unitary group of `X`, `ψ_U` is the generic character,
  `ρ = conjWeylRep` is the action on the values of `φ`, and `t` is a linear form on these values.

## Relation to the literature

See `MainProof.MainInequality.SeesawIdentity` for related work.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open MeasureTheory ComplexConjugate
noncomputable section
section

namespace AdmissibleData
variable {P : Parameters} (D : AdmissibleData P) (g : GInf D.E (D.signsY 0))
  (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ)

/-- The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form
`t`: the form `𝒫 φ` represents the Bessel period of `φ`. The measure on `[R₀]` is `besselMeasure`;
another Haar measure on `R₀(𝔸)` would multiply `𝒫` by a positive constant, which can be absorbed
in `t`. -/
def poincareAt (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) :
    D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  rieszMap ((D.gradingY 0).besselPeriodOn (odd_two_mul_add_one D.ϱ)
    D.SourceForm (D.PrincipalForm (D.spaceY 0)) g t)

end AdmissibleData

end

end
