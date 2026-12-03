module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints

/-!
# Rational coordinates and adjoints of adelic matrices

Rational coordinates conjugate by the point of a hermitian space. The matrix entries
characterise rational points, and the forms define the adjoint of a map.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace UnitaryGroups

open Matrix Fintype Space

section RationalCoordinates

variable {ι : Type*} {E : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} (V : Space E ι ε)

/-- For a space (J, x) and g in G, the adelic matrix x g x⁻¹ of g in rational coordinates. This is
the matrix of an element of U(J)(𝔸), and it is multiplicative in g. -/
def Space.ratCoordMatrix : G E ε →* Matrix ι ι (𝔸 E) where
  toFun g := V.toRatCoords g
  map_one' := by simp
  map_mul' := by simp

end RationalCoordinates

section RationalPoints

variable {E : Type*} [Field E] [CMType E] {ι : Type _} [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} {V : Space E ι ε}

/-- An adelic point lies in the group `V.Γ` of rational points if and only if all entries of its
matrix in rational coordinates come from `E` under the diagonal embedding `NumberFields.toAdele`. -/
lemma Space.mem_Gamma_iff_ratCoordMatrix {g : G E ε} :
    g ∈ V.Γ ↔ ∀ i k : ι, V.ratCoordMatrix g i k ∈ toAdele.range :=
  mem_Gamma_iff_range _

end RationalPoints

namespace Space

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} {V : Space E ι ε}

lemma ratCoordMatrix_eq (g : G E ε) : V.ratCoordMatrix g = V.x * g.adeleMatrix * V.x⁻¹ := rfl

end Space

section Adjoint

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} (V : Space E ι ε) (V' : Space E ι' ε')

/-- The adjoint J⁻¹yᴴJ' of an adelic map y from the space with Gram matrix J to the space with
Gram matrix J'. -/
noncomputable def Space.formAdjoint (y : Matrix ι' ι (𝔸 E)) : Matrix ι ι' (𝔸 E) :=
  V.J⁻¹.map toAdele * yᴴ * V'.J.map toAdele

end Adjoint

end UnitaryGroups

end
