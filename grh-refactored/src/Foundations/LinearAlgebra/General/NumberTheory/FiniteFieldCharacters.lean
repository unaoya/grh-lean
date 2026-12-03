module

public import Foundations.LinearAlgebra.Base

/-! # Characters of finite fields and their algebraic closures -/

open MatrixAlgebra

@[expose] public section

noncomputable section

namespace MatrixAlgebra

open Function

variable (k : Type*) [Field k] [Finite k]

/-- A chosen injective multiplicative character from the algebraic closure of `k` to `ℂ`
(arbitrary if there is none). For finite `k` one exists (`Existence.exists_injective_mulChar`), so the
chosen character is injective (the instance `Existence.faithfulChar_injective`). -/
def faithfulChar : MulChar (AlgebraicClosure k) ℂ :=
  Classical.epsilon fun T : MulChar (AlgebraicClosure k) ℂ ↦ Injective T

/-- The field K is algebraically closed and the multiplicative character T : K → ℂ is injective,
so it embeds K^× in ℂ^×. -/
class IsFaithfulMulChar (K : Type*) [Field K] (T : outParam (MulChar K ℂ)) :
    Prop extends IsAlgClosed K where
  /-- The character T is injective. -/
  injective : Injective T

end MatrixAlgebra

end

namespace MatrixAlgebra

variable {k : Type*} [Field k] [Finite k]

/-- The characteristic of a finite field is prime. -/
instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

end MatrixAlgebra
