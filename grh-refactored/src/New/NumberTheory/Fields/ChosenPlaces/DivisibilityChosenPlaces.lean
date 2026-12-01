module

public import New.Setting.AdmissibleDataCore
public import New.NumberTheory.Fields.DataExistence.ReductionDataExistence
public import New.NumberTheory.PrimeSums
public import New.Setting.CMConstants.VacuumCMConstants
public import Lib.CM.FiniteLattices
public import Lib.Weil.ThetaFunctionals.CanonicalTheta
public import New.NumberTheory.Zeros.PrimeError
public import Lib.General.NumberTheory.IntegralElementsNorm
public import Lib.General.Algebra.AdicCompletion

/-!
# The p-adic size of the chosen-level generator

The conjugate of the integral generator `D.piMBar` has p-adic norm at most `1`.
-/

@[expose] public section

namespace New.Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The p-adic norm of `star D.piMBar` at the specified embedding is at most `1`. -/
lemma norm_star_piMBar_le_one : ‖ιₚ (star D.piMBar)‖ ≤ 1 :=
  norm_le_one_of_isIntegral (ιₚ.comp (starRingEnd _)) D.piMBar.prop.algebraMap

end New.Data
