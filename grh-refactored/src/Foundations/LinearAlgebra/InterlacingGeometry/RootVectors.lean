module

public import Mathlib.Data.Int.Basic

/-!
# Simple roots in the coordinate basis
-/

@[expose] public section

namespace MatrixAlgebra

variable {k : ℕ}

/-- The integer vector `ρ = e_{a'} - e_a`: its entry at `a'` is `1`, at `a` it is `-1`, and the
other entries are `0` (for `a ≠ a'`). For `a' = a + 1` it is minus the simple root
`e_a - e_{a + 1}` of `GL_k`. -/
def rootVector (a a' b : Fin k) : ℤ :=
  (if b = a' then 1 else 0) - if b = a then 1 else 0

end MatrixAlgebra
