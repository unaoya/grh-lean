module

public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import NumberTheory.NumberFields.Adelic.Unitary.Hilbert90
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.ProfiniteRing

section WittTheorem

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

namespace MatrixAlgebra.HasLeftInv
end MatrixAlgebra.HasLeftInv
namespace MatrixAlgebra.IsPrimitiveMatrix
end MatrixAlgebra.IsPrimitiveMatrix
namespace UnitaryGroups.Filling
end UnitaryGroups.Filling

@[expose] public section

section QuasiReflection

open Matrix IsLocalRing

namespace UnitaryGroups

variable {R n k : Type*} [DecidableEq k] [CommRing R] [Fintype n] [DecidableEq n]
  (O : Subring R) (X : Matrix n k R) [StarRing R] {J : Matrix n n R}

/-- The involution of a local ring induces an involution of its residue field. -/
noncomputable instance instStarRingResidueField_representations [IsLocalRing R] :
    StarRing (ResidueField R) where
  star := ResidueField.mapEquiv starRingAut
  star_involutive := by simp [Function.Involutive, residue_surjective.forall]
  star_mul := by simp [mul_comm]
  star_add := by simp

end UnitaryGroups

end QuasiReflection
end

end WittTheorem
