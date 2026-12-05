module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Adjugate under matrix conjugation
-/

@[expose] public section

namespace MatrixAlgebra

open Matrix

variable {k : ℕ} {R : Type} [CommRing R]

/-- The adjugate commutes with conjugation: if `A B = 1`, then `B adj(A M B) A = adj(M)`. -/
lemma mul_adjugate_conj_mul {A B : Matrix (Fin k) (Fin k) R} (hAB : A * B = 1)
    (M : Matrix (Fin k) (Fin k) R) : B * (A * M * B).adjugate * A = M.adjugate :=
  calc B * (A * M * B).adjugate * A
      = B * B.adjugate * M.adjugate * (A.adjugate * A) := by
        simp only [adjugate_mul_distrib, mul_assoc]
    _ = M.adjugate := by simp [mul_adjugate, adjugate_mul, smul_smul, ← det_mul, hAB]

end MatrixAlgebra
