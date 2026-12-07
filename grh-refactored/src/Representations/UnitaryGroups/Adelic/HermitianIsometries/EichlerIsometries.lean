module

public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
public import Foundations.LinearAlgebra.General.Groups.BesselGroups

/-!
# Eichler isometries and the frame Gram matrix

Eichler maps are unitary. The frame Gram matrix of an inverse is the adjoint of the
frame Gram matrix of the original element for a hermitian invertible split form.
-/

open MatrixAlgebra

@[expose] public section

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `MatrixAlgebra.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `UnitaryGroups.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/

section EichlerMaps

open Matrix Fintype Fin

namespace UnitaryGroups

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of the Eichler map v ↦ v + h(u, v)x − h(x, v)(u + ςx), where h is the form of J.

A variant of the standard Eichler transformation of a hermitian form, without the usual conditions
on x, u, ς that make it an isometry. -/
noncomputable def eichlerMap (J : Matrix n n A) (x : n → A) (u : n → A) (ς : A) : Matrix n n A :=
  1 + vecMulVec x (star u ᵥ* J) - vecMulVec (u + ς • x) (star x ᵥ* J)

lemma eichlerMap_mulVec {J : Matrix n n A} {x u : n → A} {ς : A} (v : n → A) :
    eichlerMap J x u ς *ᵥ v = v + (star u ⬝ᵥ J *ᵥ v) • x - (star x ⬝ᵥ J *ᵥ v) • (u + ς • x) := by
  simp [eichlerMap, sub_mulVec, add_mulVec, vecMulVec_mulVec, dotProduct_mulVec]

/-- Let `J` be hermitian, with form h(v, w) = vᴴ J w. Suppose `x` is isotropic for h, `u` is
orthogonal to `x`, and `ς + star ς = h(u, u)`. Then the Eichler map `UnitaryGroups.eichlerMap J x u ς` is the
matrix of an element of the unitary group `MatrixAlgebra.U J`. -/
lemma exists_unitary_eq_eichlerMap {J : Matrix n n A} {x u : n → A} {ς : A} (hJ : Jᴴ = J)
    (hxx : star x ⬝ᵥ J *ᵥ x = 0) (hux : star u ⬝ᵥ J *ᵥ x = 0)
    (hς : ς + star ς = star u ⬝ᵥ J *ᵥ u) :
    ∃ e : U J, e = eichlerMap J x u ς := by
  -- The Eichler map `e'` of `-u` and `star ς` is both the inverse of `e` and its adjoint for the
  -- form of `J`. Each matrix identity is applied to a vector and expanded.
  set e : Matrix n n A := eichlerMap J x u ς with he
  set e' : Matrix n n A := eichlerMap J x (-u) (star ς) with he'
  have hxu : star x ⬝ᵥ J *ᵥ u = 0 := by rw [← star_dotProduct_mulVec_comm hJ, hux, star_zero]
  have mul_inv : e * e' = 1 := by
    refine ext_iff_mulVec.2 fun v ↦ ?_
    simp only [he, he', ← mulVec_mulVec, one_mulVec, eichlerMap_mulVec, mulVec_add, mulVec_sub,
      mulVec_smul, mulVec_neg,
      star_neg, neg_dotProduct, hxx, hux, hxu, ← hς]
    module
  have inv_mul : e' * e = 1 := mul_eq_one_comm.1 mul_inv
  have adjoint : eᴴ * J = J * e' := by
    refine ext_iff_mulVec.2 fun v ↦ ?_
    simp only [he, he', eichlerMap, conjTranspose_sub, conjTranspose_add, conjTranspose_one,
      conjTranspose_vecMulVec, star_vecMul, hJ, star_star, star_add, star_smul, star_neg,
      ← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      ← dotProduct_mulVec, add_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul,
      mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul]
    module
  exact ⟨⟨⟨e, e', mul_inv, inv_mul⟩,
    show eᴴ * J * e = J by rw [adjoint, mul_assoc, inv_mul, mul_one]⟩, rfl⟩

variable {𝔰 : Shape} {T : 𝔰.Form A} {γ : T.G}

open MatrixAlgebra.Filling in
/-- The matrix `T.frameGram γ` is `fᴴ J (γ f)`, where `J = T.splitGram` and `frameImage γ` consists
of the columns of `γ` at the frame indices, so that `f = frameImage 1` is the frame itself. -/
lemma Filling.frameGram_eq_frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
    T.frameGram γ =
      (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))ᴴ * (T.splitGram * frameImage γ) := by
  ext i j
  simp [frameGram, Matrix.mul_apply, Matrix.one_apply]

open MatrixAlgebra.Filling in
/-- If the split form `T.splitGram` is hermitian and invertible, then `Z(γ⁻¹) = Z(γ)ᴴ` for unitary
`γ`, where `Z(γ) = T.frameGram γ` is the matrix of the products `h(f_j, γ f_l)`. -/
@[simp↓]
lemma Filling.frameGram_inv [h : Floors.IsHermitianUnit T.splitGram] :
    T.frameGram ↑γ⁻¹ = (T.frameGram γ)ᴴ := by
  -- `J γ⁻¹ = γᴴ J` for unitary `γ`, and `J` is hermitian.
  simp [h.conjTranspose_eq, ← U.form_mul_inv_eq, frameGram]

end UnitaryGroups

end EichlerMaps
