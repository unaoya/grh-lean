module

public import AutomorphicTheory.ThetaFunction.CM.Integrality.GoodReduction
public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

/-!
# The CM curve of the parameters

The chosen complex multiple of the unit ideal of the imaginary quadratic field
defines a CM lattice and its period.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

variable (P : Parameters)

/-- The curve `𝓔 = ℂ / Ω₀ 𝓞_K`: a chosen CM lattice that is a complex multiple of `𝓞_K`.
Its lattice is scaled to give `℘''(t) = 2` at the chosen point `t` of order two.
See `latticeModule_cmCurve`. -/
def cmCurve : CMLattice P.d :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose

/-- The period of `K`: the nonzero complex multiplier `Ω₀` from the same existence witness
as `cmCurve`. Its lattice is `Ω₀ 𝓞_K` by `latticeModule_cmCurve`. -/
def cmPeriod : ℂˣ :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose

variable {P} in
/-- The lattice of the CM curve `cmCurve` is `Ω₀ 𝓞_K`, the multiple by `Ω₀` of the unit ideal of
`K = ℚ(i√d)`. -/
lemma latticeModule_cmCurve :
    P.cmCurve.latticeModule = QuadField.scaledIdeal P.d (P.cmPeriod, 1) :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose_spec

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
