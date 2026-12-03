module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs

/-!
# Integral orthonormality for standard forms

The standard signed Hermitian matrix is orthonormal at the finite places.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups.Exchange.IsOrthoIntegral

open Matrix

variable {E : Type*} [Field E] [CMType E] {n : Type*} [DecidableEq n]

attribute [local simp] UnitaryGroups.Exchange.IsOrthoIntegral

lemma of_stdForm [Fintype n] (s : n → ℤˣ) : IsOrthoIntegral (stdForm E s) := by
  simp [stdForm, apply_ite, ← Int.cast_mul, diagonal_apply]

end UnitaryGroups.Exchange.IsOrthoIntegral

end
