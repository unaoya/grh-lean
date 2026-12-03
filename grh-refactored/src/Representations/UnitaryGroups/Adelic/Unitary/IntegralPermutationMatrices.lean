module

public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions

/-!
# Integral permutation matrices

Permutation matrices over a commutative ring preserve every standard integral lattice.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section

namespace UnitaryGroups

open Matrix Equiv

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-- A permutation matrix and its inverse have entries in the subring. -/
lemma permGL_mem_intGL : permGL σ ∈ intGL n O := ⟨permGL σ, by aesop⟩

end UnitaryGroups
