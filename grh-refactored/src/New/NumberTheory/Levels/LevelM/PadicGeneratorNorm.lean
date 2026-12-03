module

public import New.Setting.Data
public import NumberTheory.NumberFields.General.NumberTheory.IntegralElementsNorm
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-!
# The p-adic size of the chosen-level generator

The conjugate of the integral generator `D.piMBar` has p-adic norm at most `1`.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The p-adic norm of `star D.piMBar` at the specified embedding is at most `1`. -/
lemma norm_star_piMBar_le_one : ‖ιₚ (star D.piMBar)‖ ≤ 1 :=
  norm_le_one_of_isIntegral (ιₚ.comp (starRingEnd _)) D.piMBar.prop.algebraMap

end New.Data
