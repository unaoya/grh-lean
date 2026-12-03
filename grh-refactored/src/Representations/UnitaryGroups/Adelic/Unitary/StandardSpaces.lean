module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs

/-!
# Standard adelic unitary spaces

A standard space has all signs equal to one and the identity adelic point.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups

variable {E : Type} [Field E] [CMType E]
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- The space `V` is standard: all its signs are `+1` and its point is the identity matrix. This
describes the standard space `stdSpace E n` without fixing the form in which the signs are
written. -/
class Space.IsStd (V : Space E n s) where
  /-- All signs at the infinite places are `+1`. -/
  signs_eq_one : s = 1
  /-- The point of `V` is the identity matrix. -/
  point_eq_one : V.x = 1

instance : (stdSpace E n).IsStd where
  signs_eq_one := rfl
  point_eq_one := rfl

end UnitaryGroups

end
