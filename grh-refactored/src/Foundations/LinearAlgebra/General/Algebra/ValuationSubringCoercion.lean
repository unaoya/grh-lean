module

public import Foundations.LinearAlgebra.Base

/-!
# Valuations associated to valuation subrings

The coercion `A x` evaluates the valuation `A.valuation` attached to a valuation subring `A`.
-/

open MatrixAlgebra

@[expose] public section

noncomputable section

namespace Existence

variable (Ω : outParam Type*) [Field Ω]

/-- A place `A` of `Ω` is read as its valuation: `A x`. -/
scoped instance instCoeFunValuationSubringForallValueGroup_galoisRepresentations : CoeFun (ValuationSubring Ω) (Ω → ·.ValueGroup) := ⟨(·.valuation)⟩

end Existence

end
