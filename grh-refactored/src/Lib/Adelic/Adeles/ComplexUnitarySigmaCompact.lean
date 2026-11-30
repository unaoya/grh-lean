module

public import Lib.Adelic.FiniteAdeles.AdditiveCharacter
public import Lib.General.LinearAlgebra.HermitianMatrices

/-!
# Sigma-compactness of the complex unitary group

The group of matrices preserving a complex form is sigma-compact.
-/

@[expose] public section

namespace New

open Matrix U

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The group U(J) of a matrix J is σ-compact. -/
instance {J : Matrix n n ℂ} : SigmaCompactSpace (U J) := inferInstance

end New
