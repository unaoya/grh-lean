module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import Foundations.Analysis.General.Measure.IntegralOperators

/-! # Continuous functions invariant under rational points -/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

namespace Weil.Exchange
end Weil.Exchange

@[expose] public section


namespace Weil.Exchange
open UnitaryGroups.Exchange

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- D is a continuous function on the adelic unitary group of W that is left invariant under the
rational points. -/
def IsAutFunction (W : Space E n s) (D : G E s → ℂ) : Prop :=
  Continuous D ∧ W.Γ.FixesLeft D

end Weil.Exchange

end
