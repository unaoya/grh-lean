module

public import AutomorphicTheory.ThetaFunction.CMConstants.VacuumCMConstants
public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField

/-!
# The fixed bound for the CM and cyclotomic constants
-/

open NumberFields

@[expose] public section


noncomputable section

namespace AdmissibleData
end AdmissibleData

namespace CyclotomicTower
namespace Parameters

open Real

/-- A bound for the constants that depend on `q₀` and `d` only. It is the sum of the constant
`P.vacuumBoundConst` in the bound for the conjugates of the integral vacuum, `2 d + 6`, `q₀`, the
absolute value of `chowlaSelbergConst d = γ - Re L'/L(1, χ_K)`, and `∑_w |log ‖Φ'(w)‖|`, where `w`
runs over the complex roots of the cyclotomic polynomial `Φ` of order `q₀`. -/
def constantBound (P : Parameters) : ℝ :=
  P.vacuumBoundConst + (2 * P.d + 6) + (P.q₀ + |chowlaSelbergConst P.d| +
    ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|)

end Parameters
end CyclotomicTower

namespace ThetaFunction
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData

open CyclotomicTower Nat Finset

variable {P : Parameters}

/-- The constant `P.constantBound`, which bounds the constants that depend only on the parameters
`P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`,
`d` and the totient `φ q₀`. -/
lemma _root_.AdmissibleData.le_constantBound :
    64 ≤ P.constantBound ∧
    P.q₀ ≤ P.constantBound ∧
    P.d ≤ P.constantBound ∧
    φ P.q₀ ≤ P.constantBound := by
  have hq₀ : (0 : ℝ) ≤ P.q₀ := P.q₀.cast_nonneg
  have hd : (64 : ℝ) < P.d := mod_cast P.sixty_four_lt_d
  have hφ : (φ P.q₀ : ℝ) ≤ P.q₀ := mod_cast totient_le P.q₀
  -- `P.constantBound` is `q₀ + 2 d + 6` plus nonnegative terms
  have h_le : P.q₀ + (2 * P.d + 6) ≤ P.constantBound := by
    have h_const : (0 : ℝ) ≤ P.vacuumBoundConst := P.vacuumBoundConst.cast_nonneg
    have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
      sum_nonneg fun w _ ↦ abs_nonneg _
    rw [Parameters.constantBound]
    linarith [abs_nonneg (chowlaSelbergConst P.d)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end
end ThetaFunction
