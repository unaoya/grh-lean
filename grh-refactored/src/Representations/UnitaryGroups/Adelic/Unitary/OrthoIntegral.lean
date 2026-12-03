module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs

/-!
# Integral orthonormality for standard forms

The standard signed Hermitian matrix is orthonormal at the finite places.
-/

@[expose] public section

namespace New.Exchange.IsOrthoIntegral

open Matrix

variable {E : Type*} [Field E] [CMType E] {n : Type*} [DecidableEq n]

attribute [local simp] New.Exchange.IsOrthoIntegral

lemma of_stdForm [Fintype n] (s : n → ℤˣ) : IsOrthoIntegral (stdForm E s) := by
  simp [stdForm, apply_ite, ← Int.cast_mul, diagonal_apply]

end New.Exchange.IsOrthoIntegral

end
