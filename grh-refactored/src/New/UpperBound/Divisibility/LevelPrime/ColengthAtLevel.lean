module

public import New.AutomorphicForm.SourceForms.LevelPrimeColength

/-!
# Colength at the level prime
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Matrix Finset Equiv IsSplitLevel

variable {P : Parameters} (D : Data P)

variable [PadicPlace D.N]

/-- In the standard integral source forms, the forms sent by `Up ^ (ϱ + 1)` to integral source
forms at `D.diagPointN 0` have colength dividing `N ^ (degree * (ϱ + 2))`. Here `degree` is the sum
over classes and basis vectors of the degrees in the last variable. -/
lemma upIntegralExponent_spec :
    ColengthDvd (IntegralFormAt D.SourceForm 1) D.UpIntegralForm (D.N ^ D.upIntegralExponent) :=
  D.colengthDvd_comap_upOperator_pow (D.ϱ + 1)

end New.Data

end
