module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology

/-!
# Matrices over the finite adeles

These lemmas describe the entrywise embedding of a matrix into the finite adeles and its
compatibility with conjugate transpose and scalar multiplication.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

namespace NumberFields.Filling

open NumberField Matrix Module

variable {E m n : Type} [Field E] [NumberField E] [IsCMField E]

/-- For a matrix over `E`, the matrix over the finite adeles of `E` obtained by embedding each
entry. -/
abbrev finAdeleMatrix (M : Matrix m n E) : Matrix m n (𝔸f E) := M.map ((↑) : E → 𝔸f E)

lemma finAdeleMatrix_conjTranspose (M : Matrix m n E) :
    finAdeleMatrix Mᴴ = (finAdeleMatrix M)ᴴ := by aesop

/-- A complex embedding of a CM field commutes with conjugation, hence with the conjugate
transpose of matrices. -/
lemma map_conjTranspose (M : Matrix m n E) (φ : E →+* ℂ) : Mᴴ.map φ = (M.map φ)ᴴ := by aesop

omit [IsCMField E] in
@[simp]
lemma finAdeleMatrix_smul (M : Matrix m n E) (a : E) :
    finAdeleMatrix (a • M) = (a : 𝔸f E) • finAdeleMatrix M := by aesop

end NumberFields.Filling
