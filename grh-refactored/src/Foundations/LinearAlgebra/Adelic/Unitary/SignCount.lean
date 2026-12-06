module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Order.Units

/-! # Count of negative signs -/

@[expose] public section

namespace NumberFields.Exchange

variable {α : Type*} [Fintype α] (a : α → ℤˣ)

/-- The number of indices `i` with sign `a i = -1`. It is additive over `a ⊕ᵥ b`, the sign vector
`Sum.elim a b` on `α ⊕ β` (`MatrixAlgebra.Exchange.negCount_sumElim`). -/
@[local simp]
def negCount : ℕ := Fintype.card {x // a x = -1}

end NumberFields.Exchange
