module

public import MainProof.Data.Defs

/-! # The logarithmic denominator budget of the regular family -/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The bound `projectionDenominatorLogBudget = f a log³ b / (m k)` for the sum over all primes of the
logarithmic denominator bounds. The numerator is `D.errorUnit`, with `f` the number of infinite
places of `E`, `b` the weight scale of the data and `a = x b` for `x` the length of the prime sum;
`m` is the number of lifts and `k = r + 1 - m`.
The former name `denominatorBudget` referred to the total allowance used for the logarithmic
denominator estimates. -/
noncomputable abbrev projectionDenominatorLogBudget : ℝ := D.errorUnit / (D.m * D.k)

end AdmissibleData
