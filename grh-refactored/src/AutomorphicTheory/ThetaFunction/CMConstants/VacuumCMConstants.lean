module

public import AutomorphicTheory.ThetaFunction.CMConstants.CMCurve

/-!
# Bounds for torsion values on the chosen CM curve

The supremum bounds the conjugates of theta values at torsion points of the CM curve.
The ceiling of this bound plus two is the constant used to scale the integral vacuum.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

open Real CMLattice

/-- The supremum of `‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖` over
`σ ∈ Gal(ℂ/K P)` and `x ∈ K P`, bounding the conjugates of the CM curve's torsion values. -/
def torsionValueBound (P : Parameters) : ℝ :=
  ⨆ (σ : Gal(ℂ/K P)) (x : K P), ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖

/-- The constant `⌈P.torsionValueBound⌉₊ + 2` in the integral vacuum estimate. -/
def vacuumBoundConst (P : Parameters) : ℕ := ⌈P.torsionValueBound⌉₊ + 2

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
