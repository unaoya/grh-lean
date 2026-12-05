module

public import AutomorphicTheory.ThetaFunction.CMConstants.VacuumCMConstants
public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField

/-!
# The fixed bound for the CM and cyclotomic constants
-/

open NumberFields

@[expose] public section

noncomputable section

namespace CyclotomicTower.Parameters

open Real

/-- A bound for the constants that depend on `q₀` and `d` only. It is the sum of the constant
`P.vacuumBoundConst` in the bound for the conjugates of the integral vacuum, `2 d + 6`, `q₀`, the
absolute value of `chowlaSelbergConst d = γ - Re L'/L(1, χ_K)`, and `∑_w |log ‖Φ'(w)‖|`, where `w`
runs over the complex roots of the cyclotomic polynomial `Φ` of order `q₀`. -/
def constantBound (P : Parameters) : ℝ :=
  P.vacuumBoundConst + (2 * P.d + 6) + (P.q₀ + |chowlaSelbergConst P.d| +
    ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|)

end CyclotomicTower.Parameters
