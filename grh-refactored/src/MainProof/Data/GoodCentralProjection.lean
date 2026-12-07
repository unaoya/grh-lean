module

public import MainProof.Data.GoodTypes
public import Representations.FiniteGL.Shintani.LabelCharacters

/-!
# The good central idempotent

The selected families of labels determine a central idempotent in the chosen group algebra.
-/

open CyclotomicTower

@[expose] public section

namespace AdmissibleData

/-- The element `e₀` is a central idempotent of the chosen finite group algebra. -/
theorem isCentralProj_e₀ {P : Parameters} (D : AdmissibleData P) :
    MatrixAlgebra.IsCentralProj D.e₀ := by
  classical
  exact FiniteGL.isCentralProj_sum_tupleIdem

end AdmissibleData
