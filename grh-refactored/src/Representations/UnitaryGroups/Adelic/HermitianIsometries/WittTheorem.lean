module

public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import NumberTheory.NumberFields.Adelic.Unitary.Hilbert90
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.ProfiniteRing

/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `MatrixAlgebra.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `MatrixAlgebra.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`NumberFields.HasPrimitiveRoot5040 E`). Over its integral finite adeles `NumberFields.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `MatrixAlgebra.Shape.Form.besselU` on it.

## Main definitions and results

* `UnitaryGroups.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `UnitaryGroups.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `MatrixAlgebra.U J` that contains all quasi-reflections.
* `UnitaryGroups.witt`: the same with `g` in `MatrixAlgebra.U J`.
* `UnitaryGroups.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `UnitaryGroups.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `UnitaryGroups.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`UnitaryGroups.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `MatrixAlgebra.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `MatrixAlgebra.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `MatrixAlgebra.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `MatrixAlgebra.Shape.Form.splitGram T`.
* `MatrixAlgebra.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `MatrixAlgebra.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `MatrixAlgebra.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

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

/-- The submodule of R^n spanned by the columns of the matrix X. -/
abbrev colSpan [Fintype k] : Submodule R (n → R) := X.mulVecLin.range

/-- The involution of a local ring induces an involution of its residue field. -/
noncomputable instance [IsLocalRing R] : StarRing (ResidueField R) where
  star := ResidueField.mapEquiv starRingAut
  star_involutive := by simp [Function.Involutive, residue_surjective.forall]
  star_mul := by simp [mul_comm]
  star_add := by simp

/-- The quasi-reflection x ↦ x − v σ⁻¹ h(v, x) in U(J), where h(v, x) = vᴴJx, J is hermitian and
invertible, and σ is a unit with σ + σ̄ = h(v, v). -/
noncomputable def quasiReflection (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (h : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) : U J :=
  U.of hJ' (1 - (↑σ⁻¹ : R) • vecMulVec v (star v ᵥ* J)) <| by
    set τ : R := ↑σ⁻¹
    have h_coeff : τ * star τ * (star v ᵥ* J ⬝ᵥ v) = star τ + τ := by
      have hτ : τ * σ = 1 := σ.inv_mul
      have hτ_star : star τ * star (σ : R) = 1 := by rw [← star_mul', hτ, star_one]
      rw [← dotProduct_mulVec, ← h]
      linear_combination star τ * hτ + τ * hτ_star
    ext i j
    simp [sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, star_vecMul, vecMulVec_mulVec,
      vecMulVec_apply, hJ]
    linear_combination (J *ᵥ v) i * (star v ᵥ* J) j * h_coeff

/-- The quasi-reflection along `v` with parameter `σ` sends `x` to `x − σ⁻¹ h(v, x) v`. -/
lemma quasiReflection_mulVec (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) (x : n → R) :
    quasiReflection hJ hJ' v σ hσ *ᵥ x = x - ((↑σ⁻¹ : R) * star v ⬝ᵥ J *ᵥ x) • v := by
  simp [quasiReflection, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_mulVec, smul_smul]

end UnitaryGroups

end QuasiReflection

namespace UnitaryGroups

/-!
## Witt's theorem over a field with involution

Witt's extension theorem for an invertible hermitian matrix `J` over a field with an involution that
is not the identity (some `z - star z` is a unit).

The columns are matched one at a time, each by at most two quasi-reflections that fix the columns
already matched.
-/

section Witt

open Matrix Finset

variable {R n k : Type _} [Field R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {X Y : Matrix n k R}

open MatrixAlgebra.HasLeftInv in
omit [DecidableEq n] in
lemma _root_.MatrixAlgebra.HasLeftInv.injective_mulVec (hX : HasLeftInv X) : X.mulVec.Injective :=
  let ⟨L, (hL : L * X = 1)⟩ := hX
  Function.LeftInverse.injective (g := L.mulVec) fun x ↦ by simp [hL]

open MatrixAlgebra.HasLeftInv in
/-- A matrix `X` over a field whose map `x ↦ X *ᵥ x` has trivial kernel has a left inverse. -/
lemma _root_.MatrixAlgebra.HasLeftInv.of_ker_le_bot (h_ker : X.mulVecLin.ker ≤ ⊥) : HasLeftInv X := by
  obtain ⟨g, hg⟩ := X.toLin'.exists_leftInverse_of_injective (le_bot_iff.1 h_ker)
  refine ⟨g.toMatrix', toLin'.injective ?_⟩
  rw [toLin'_mul, toLin'_toMatrix', hg, toLin'_one]

open MatrixAlgebra.HasLeftInv in
/-- A nonzero vector over a field, read as a matrix with one column, has a left inverse. -/
lemma _root_.MatrixAlgebra.HasLeftInv.of_ne_zero {x : n → R} (h_ne : x ≠ 0) : HasLeftInv (replicateCol Unit x) := by
  obtain ⟨i, hi⟩ : ∃ i : n, x i ≠ 0 := Function.ne_iff.1 h_ne
  exact ⟨single () i (x i)⁻¹, by aesop⟩

omit [Fintype k] [DecidableEq k] in
/-- Pull the row of a supplied left inverse back through an invertible matrix. -/
noncomputable def dualColumnRow (L : Matrix k n R) (A : Matrix n n R) (j : k) : n → R :=
  L j ᵥ* A⁻¹

omit [Fintype k] in
/-- The pulled-back row evaluates to the Kronecker delta on the columns. -/
lemma dualColumnRow_spec {L : Matrix k n R} (hL : L * X = 1) {A : Matrix n n R}
    (hA : IsUnit A) (j i : k) :
    dualColumnRow L A j ⬝ᵥ A *ᵥ X.col i = if j = i then 1 else 0 := by
  rw [dotProduct_mulVec, dualColumnRow, vecMul_vecMul,
    nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), vecMul_one]
  change (L * X) j i = _
  rw [hL, one_apply]

open MatrixAlgebra.Filling in
/-- Write a supplied coordinate basis of a subspace as the columns of a matrix. -/
noncomputable def Filling.columnBasisMatrix (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) : Matrix n (Fin d) R :=
  (L.subtype ∘ₗ e.toLinearMap).toMatrix'

open MatrixAlgebra.Filling in
/-- The matrix has a left inverse and its column space is the original subspace. -/
lemma Filling.columnBasisMatrix_spec (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) :
    HasLeftInv (columnBasisMatrix L e) ∧ colSpan (columnBasisMatrix L e) = L := by
  let f : (Fin d → R) →ₗ[R] n → R := L.subtype ∘ₗ e.toLinearMap
  have h_lin : (columnBasisMatrix L e).mulVecLin = f := by
    rw [columnBasisMatrix, ← toLin'_apply', toLin'_toMatrix']
  have h_ker : f.ker = ⊥ := by simp [f, LinearMap.ker_comp]
  have h_range : f.range = L := by simp [f]
  exact ⟨.of_ker_le_bot (by rw [h_lin, h_ker]), by rw [colSpan, h_lin, h_range]⟩

open MatrixAlgebra.Filling in
/-- Express a supplied projection onto the subspace in the coordinates of its column basis. -/
noncomputable def Filling.columnBasisLeftInverse (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) (P : (n → R) →ₗ[R] L) : Matrix (Fin d) n R :=
  (e.symm.toLinearMap ∘ₗ P).toMatrix'

open MatrixAlgebra.Filling in
/-- A projection fixing the subspace gives the left inverse in the chosen basis. -/
lemma Filling.columnBasisLeftInverse_spec (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) (P : (n → R) →ₗ[R] L) (hP : P.comp L.subtype = LinearMap.id) :
    columnBasisLeftInverse L e P * columnBasisMatrix L e = 1 := by
  rw [columnBasisLeftInverse, columnBasisMatrix, ← LinearMap.toMatrix'_comp,
    ← LinearMap.comp_assoc, LinearMap.comp_assoc L.subtype P e.symm.toLinearMap, hP]
  simp

open MatrixAlgebra.Filling in
/-- A subspace `L` of `n → R` has a basis written as the columns of an `n × d` matrix `x`, where `d`
is the dimension of `L`: `x` has a left inverse and its column space is `L`.
For a supplied basis, `Filling.columnBasisMatrix` and `Filling.columnBasisMatrix_spec` give a
matrix with that column space. -/
lemma Filling.exists_hasLeftInv_colSpan_eq (L : Submodule R (n → R)) :
    ∃ x : Matrix n (Fin (Module.finrank R L)) R, HasLeftInv x ∧ colSpan x = L := by
  let e : (Fin (Module.finrank R L) → R) ≃ₗ[R] L := .ofFinrankEq _ _ (by simp)
  exact ⟨_, columnBasisMatrix_spec L e⟩

variable [StarRing R] {J : Matrix n n R}

open MatrixAlgebra.HasLeftInv in
omit [DecidableEq n] in
lemma _root_.MatrixAlgebra.HasLeftInv.of_isUnit_gram (h_gram : IsUnit (Xᴴ * J * X)) : HasLeftInv X :=
  ⟨h_gram.unit⁻¹.val * (Xᴴ * J), by rw [Matrix.mul_assoc, h_gram.val_inv_mul]⟩

/-- A trace lift using an element moved by the involution. -/
def traceLift (z c : R) : R :=
  z * (c - star z) / (z - star z)

/-- The trace lift of an invariant scalar is nonzero. -/
lemma traceLift_ne_zero {z c : R} (hz : IsUnit (z - star z)) (hc : star c = c) :
    traceLift z c ≠ 0 := by
  have h_skew : z - star z ≠ 0 := hz.ne_zero
  have hz_ne : z ≠ 0 := by grind [star_eq_zero]
  have hc_ne : c - star z ≠ 0 := by grind [star_star]
  exact div_ne_zero (mul_ne_zero hz_ne hc_ne) h_skew

/-- The lift has the prescribed trace. -/
lemma traceLift_spec {z c : R} (hz : IsUnit (z - star z)) (hc : star c = c) :
    traceLift z c + star (traceLift z c) = c := by
  have h_trace : z * (c - star z) / (z - star z) + star z * (c - z) / (star z - z) = c := by
    have h_skew : z - star z ≠ 0 := hz.ne_zero
    grind
  simpa [traceLift, hc] using h_trace

/-- The parameter h(y, y − x) of the quasi-reflection taking x to y. -/
def reflectionParameter (J : Matrix n n R) (x y : n → R) : R :=
  star y ⬝ᵥ J *ᵥ (y - x)

omit [DecidableEq n] in
/-- The parameter has the trace required for reflection along x − y. -/
lemma reflectionParameter_trace (hJ : Jᴴ = J) {x y : n → R}
    (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y) :
    reflectionParameter J x y + star (reflectionParameter J x y) =
      star (x - y) ⬝ᵥ J *ᵥ (x - y) := by
  simp only [reflectionParameter, star_dotProduct_mulVec_comm hJ, star_sub, sub_dotProduct,
    mulVec_sub, dotProduct_sub, hxy]
  ring

/-- Reflection with parameter h(y, y − x) sends x to y. -/
lemma quasiReflection_mulVec_eq_of_equal_norm (hJ : Jᴴ = J) (hJ' : IsUnit J)
    {x y : n → R} (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y)
    (hne : reflectionParameter J x y ≠ 0) :
    quasiReflection hJ hJ' (x - y) (Units.mk0 _ hne) (reflectionParameter_trace hJ hxy) *ᵥ x = y := by
  have h_form : star (x - y) ⬝ᵥ J *ᵥ x = (Units.mk0 _ hne : Rˣ) := by
    simp [reflectionParameter, mulVec_sub, hxy]
  exact (quasiReflection_mulVec hJ hJ' _ (Units.mk0 _ hne) _ x).trans (by
    rw [h_form, Units.inv_mul, one_smul, sub_sub_cancel])

/-- The quasi-reflection along x − y taking x to y. -/
noncomputable def matchingReflection (hJ : Jᴴ = J) (hJ' : IsUnit J) {x y : n → R}
    (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y) (hne : star y ⬝ᵥ J *ᵥ (y - x) ≠ 0) : U J :=
  quasiReflection hJ hJ' (x - y) (Units.mk0 (reflectionParameter J x y) hne)
    (reflectionParameter_trace hJ hxy)

/-- The matching reflection sends x to y and fixes vectors orthogonal to x − y. -/
lemma matchingReflection_spec (hJ : Jᴴ = J) (hJ' : IsUnit J) {x y : n → R}
    (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y) (hne : star y ⬝ᵥ J *ᵥ (y - x) ≠ 0) :
    let r := matchingReflection hJ hJ' hxy hne
    r *ᵥ x = y ∧ ∀ z : n → R, star (x - y) ⬝ᵥ J *ᵥ z = 0 → r *ᵥ z = z := by
  refine ⟨quasiReflection_mulVec_eq_of_equal_norm hJ hJ' hxy hne, fun z hz ↦ ?_⟩
  exact (quasiReflection_mulVec hJ hJ' (x - y) (Units.mk0 _ hne) _ z).trans (by
    rw [hz, mul_zero, zero_smul, sub_zero])

open scoped Classical in
/-- Select a dual row pairing nontrivially with both vectors, using the sum if needed. -/
noncomputable def wittRepairRow (J : Matrix n n R) (x y a b : n → R) : n → R :=
  if a ⬝ᵥ J *ᵥ y ≠ 0 then a
  else if b ⬝ᵥ J *ᵥ x ≠ 0 then b
  else a + b

/-- The preliminary reflection that gives a nonzero parameter for column matching. -/
noncomputable def wittRepair (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (z : R) (hz : IsUnit (z - star z)) (u : n → R) : U J :=
  let c := star (star u) ⬝ᵥ J *ᵥ star u
  have hc : star c = c := star_dotProduct_mulVec_comm hJ (star u) (star u)
  quasiReflection hJ hJ' (star u) (Units.mk0 (traceLift z c) (traceLift_ne_zero hz hc))
    (traceLift_spec hz hc)

open scoped Classical in
/-- Apply the reflection that matches the specified column when its parameter is nonzero. -/
noncomputable def wittMatchColumn (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (g : U J) (j : k) : U J :=
  let x : n → R := (g : Matrix n n R) *ᵥ X.col j
  let y : n → R := Y.col j
  have hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y := by
    change star (g *ᵥ X.col j) ⬝ᵥ J *ᵥ (g *ᵥ X.col j) = star (Y.col j) ⬝ᵥ J *ᵥ Y.col j
    rw [U.form_mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec]
    exact congrFun₂ h_gram j j
  if h : reflectionParameter J x y ≠ 0 then
    let σ : Rˣ := Units.mk0 (reflectionParameter J x y) h
    let r : U J := quasiReflection hJ hJ' (x - y) σ (reflectionParameter_trace hJ hxy)
    r * g
  else g

open scoped Classical in
/-- Match one column, applying a preliminary reflection if its matching parameter vanishes. -/
noncomputable def wittColumnStep (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (z : R) (hz : IsUnit (z - star z)) (L_X L_Y : Matrix k n R)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (g : U J) (j : k) : U J :=
  let g' := if star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0 then g else
    let a := dualColumnRow L_X (J * (g : Matrix n n R)) j
    let b := dualColumnRow L_Y J j
    let u := wittRepairRow J (g *ᵥ X.col j) (Y.col j) a b
    wittRepair hJ hJ' z hz u * g
  wittMatchColumn (X := X) (Y := Y) hJ hJ' h_gram g' j

omit [Fintype k] in
private lemma wittColumnStep_spec (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (z : R) (hz : IsUnit (z - star z)) {L_X L_Y : Matrix k n R}
    (hL_X : L_X * X = 1) (hL_Y : L_Y * Y = 1)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H)
    {s : List k} {g : U J} (hg : g ∈ H) (hs : ∀ i ∈ s, g *ᵥ X.col i = Y.col i)
    {j : k} (hj : j ∉ s) :
    let g' := wittColumnStep (X := X) (Y := Y) hJ hJ' z hz L_X L_Y h_gram g j
    g' ∈ H ∧ ∀ i ∈ s ++ [j], g' *ᵥ X.col i = Y.col i := by
  have h_col (i j : k) : star (X.col i) ⬝ᵥ J *ᵥ X.col j = star (Y.col i) ⬝ᵥ J *ᵥ Y.col j := by
    rw [dotProduct_mulVec, dotProduct_mulVec]
    exact congrFun₂ h_gram i j
  have mul_act (g₁ g₂ : U J) (x : n → R) :
      (g₁ * g₂ : U J) *ᵥ x = (g₁ : Matrix n n R) *ᵥ (g₂ : Matrix n n R) *ᵥ x := by simp
  have reflect (g : U J) (hg : g ∈ H) (hs : ∀ i ∈ s, g *ᵥ X.col i = Y.col i)
      (h_ne : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0) :
      let g' := wittMatchColumn (X := X) (Y := Y) hJ hJ' h_gram g j
      g' ∈ H ∧ ∀ i ∈ s ++ [j], g' *ᵥ X.col i = Y.col i := by
    have h_param : reflectionParameter J ((g : Matrix n n R) *ᵥ X.col j) (Y.col j) ≠ 0 := h_ne
    simp only [wittMatchColumn, dite_eq_left h_param]
    have hxy : star (g *ᵥ X.col j) ⬝ᵥ J *ᵥ (g *ᵥ X.col j) =
        star (Y.col j) ⬝ᵥ J *ᵥ Y.col j := by rw [U.form_mulVec_mulVec, h_col]
    let r : U J := matchingReflection hJ hJ' (x := (g : Matrix n n R) *ᵥ X.col j)
      (y := Y.col j) hxy h_ne
    have hr : r ∈ H := hH ((g : Matrix n n R) *ᵥ X.col j - Y.col j)
      (Units.mk0 _ h_ne) (reflectionParameter_trace hJ hxy)
    change r * g ∈ H ∧ ∀ i ∈ s ++ [j], (r * g : U J) *ᵥ X.col i = Y.col i
    obtain ⟨h_map, h_fix⟩ := matchingReflection_spec hJ hJ' (x := (g : Matrix n n R) *ᵥ X.col j)
      (y := Y.col j) hxy h_ne
    refine ⟨mul_mem hr hg, fun i hi ↦ ?_⟩
    rcases List.mem_append.1 hi with hi | hi
    · have h_orth : star (g *ᵥ X.col j - Y.col j) ⬝ᵥ J *ᵥ g *ᵥ X.col i = 0 := by
        rw [star_sub, sub_dotProduct, U.form_mulVec_mulVec, h_col, hs i hi, sub_self]
      rw [mul_act]
      exact (h_fix _ h_orth).trans (hs i hi)
    · obtain rfl := List.mem_singleton.1 hi
      rw [mul_act]
      exact h_map
  by_cases! h_zero : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0
  · simpa only [wittColumnStep, ite_eq_left h_zero] using reflect g hg hs h_zero
  let a := dualColumnRow L_X (J * (g : Matrix n n R)) j
  let b := dualColumnRow L_Y J j
  have ha (i : k) : a ⬝ᵥ J *ᵥ g *ᵥ X.col i = if j = i then 1 else 0 := by
    simpa using dualColumnRow_spec hL_X (hJ'.mul (g : GL n R).isUnit) j i
  have hb (i : k) : b ⬝ᵥ J *ᵥ Y.col i = if j = i then 1 else 0 :=
    dualColumnRow_spec hL_Y hJ' j i
  let u := wittRepairRow J (g *ᵥ X.col j) (Y.col j) a b
  have ⟨hu_s, hu_Y, hu_X⟩ : (∀ i ∈ s, u ⬝ᵥ J *ᵥ Y.col i = 0) ∧
      u ⬝ᵥ J *ᵥ Y.col j ≠ 0 ∧ u ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0 := by
    have ha_s (i : k) (hi : i ∈ s) : a ⬝ᵥ J *ᵥ Y.col i = 0 := by
      have hji : j ≠ i := fun e ↦ hj (e ▸ hi)
      rw [← hs i hi, ha, ite_eq_right hji]
    have hb_s (i : k) (hi : i ∈ s) : b ⬝ᵥ J *ᵥ Y.col i = 0 := by
      have hji : j ≠ i := fun e ↦ hj (e ▸ hi)
      rw [hb, ite_eq_right hji]
    have ha_x : a ⬝ᵥ J *ᵥ g *ᵥ X.col j = 1 := (ha j).trans (ite_eq_left (c := j = j) rfl)
    have hb_y : b ⬝ᵥ J *ᵥ Y.col j = 1 := (hb j).trans (ite_eq_left (c := j = j) rfl)
    by_cases ha_j : a ⬝ᵥ J *ᵥ Y.col j ≠ 0
    · have hu : u = a := by simp only [u, wittRepairRow, ite_eq_left ha_j]
      rw [hu]
      exact ⟨ha_s, ha_j, ha_x.trans_ne one_ne_zero⟩
    by_cases hb_j : b ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0
    · have hu : u = b := by simp only [u, wittRepairRow, ite_eq_right ha_j, ite_eq_left hb_j]
      rw [hu]
      exact ⟨hb_s, hb_y.trans_ne one_ne_zero, hb_j⟩
    have hu : u = a + b := by simp only [u, wittRepairRow, ite_eq_right ha_j, ite_eq_right hb_j]
    rw [hu]
    refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
    · rw [add_dotProduct, ha_s i hi, hb_s i hi, zero_add]
    · rw [add_dotProduct, not_not.mp ha_j, hb_y, zero_add]
      exact one_ne_zero
    · rw [add_dotProduct, not_not.mp hb_j, ha_x, add_zero]
      exact one_ne_zero
  let c := star (star u) ⬝ᵥ J *ᵥ star u
  have hc : star c = c := star_dotProduct_mulVec_comm hJ (star u) (star u)
  let σ := Units.mk0 (traceLift z c) (traceLift_ne_zero hz hc)
  have hσ : (σ : R) + star (σ : R) = c := traceLift_spec hz hc
  let ρ := wittRepair hJ hJ' z hz u
  have hρ (x : n → R) : ρ *ᵥ x = x - ((↑σ⁻¹ : R) * u ⬝ᵥ J *ᵥ x) • star u := by
    change (quasiReflection hJ hJ' (star u) σ hσ : Matrix n n R) *ᵥ x = _
    rw [quasiReflection_mulVec, star_star]
  have hr : ρ ∈ H := hH (star u) σ hσ
  have hs' (i : k) (hi : i ∈ s) : (ρ * g : U J) *ᵥ X.col i = Y.col i := by
    rw [mul_act, hs i hi, hρ, hu_s i hi, mul_zero, zero_smul, sub_zero]
  have h_ne : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (ρ * g : U J) *ᵥ X.col j) ≠ 0 := by
    have h_value : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (ρ * g : U J) *ᵥ X.col j) =
        ↑σ⁻¹ * u ⬝ᵥ J *ᵥ g *ᵥ X.col j * star (u ⬝ᵥ J *ᵥ Y.col j) := by
      rw [mul_act, hρ, ← sub_add, mulVec_add, dotProduct_add, h_zero, zero_add, mulVec_smul,
        dotProduct_smul, ← star_dotProduct_mulVec_comm hJ (star u), star_star, smul_eq_mul]
    rw [h_value]
    exact mul_ne_zero (mul_ne_zero σ⁻¹.ne_zero hu_X) (star_ne_zero.2 hu_Y)
  have hstep : wittColumnStep (X := X) (Y := Y) hJ hJ' z hz L_X L_Y h_gram g j =
      wittMatchColumn (X := X) (Y := Y) hJ hJ' h_gram (ρ * g) j := by
    simp only [wittColumnStep, h_zero, ne_eq, not_true_eq_false, ite_false, ρ, u, a, b]
  rw [hstep]
  exact reflect (ρ * g) (mul_mem hr hg) hs' h_ne

/-- Compose the quasi-reflections matching the columns in a supplied order. -/
noncomputable def wittTransportOrdered (hJ : Jᴴ = J) (hJ' : IsUnit J) (z : R)
    (hz : IsUnit (z - star z)) (L_X L_Y : Matrix k n R) (order : List k)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) : U J :=
  order.foldl (wittColumnStep (X := X) (Y := Y) hJ hJ' z hz L_X L_Y h_gram) 1

omit [Fintype k] in
/-- The ordered transport matches every listed column and lies in a subgroup containing
the quasi-reflections, provided the column list has no duplicates. -/
lemma wittTransportOrdered_spec (hJ : Jᴴ = J) (hJ' : IsUnit J) (z : R)
    (hz : IsUnit (z - star z)) {L_X L_Y : Matrix k n R} (hL_X : L_X * X = 1)
    (hL_Y : L_Y * Y = 1) (order : List k) (h_order : order.Nodup)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H) :
    let g := wittTransportOrdered hJ hJ' z hz L_X L_Y order h_gram
    g ∈ H ∧ ∀ i ∈ order, g *ᵥ X.col i = Y.col i := by
  induction order using List.reverseRecOn with
  | nil => simp [wittTransportOrdered]
  | append_singleton s j ih =>
    have h_split := List.nodup_append.mp h_order
    have hj' : j ∉ s := fun h ↦ h_split.2.2 j h j (by simp) rfl
    have hs := h_split.1
    obtain ⟨hg, hgs⟩ := ih hs
    simpa only [wittTransportOrdered, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      wittColumnStep_spec hJ hJ' z hz hL_X hL_Y h_gram H hH hg hgs hj'

/-- Witt's theorem by quasi-reflections: over a field with involution having some z ≠ z̄, for
invertible hermitian J and a subgroup H of the unitary group U(J) containing all quasi-reflections
x ↦ x − v σ⁻¹ vᴴJx, left invertible X, Y with XᴴJX = YᴴJY satisfy gX = Y for some g in H.

A variant of Witt's extension theorem for nondegenerate hermitian forms.
With a column order, left inverses and a skew element, `wittTransportOrdered` constructs an
isometry. -/
lemma witt_of_quasiReflection_mem (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R}
    (hJ : Jᴴ = J) (hJ' : IsUnit J) (hX : HasLeftInv X) (hY : HasLeftInv Y)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H) :
    ∃ g ∈ H, (g : Matrix n n R) * X = Y := by
  obtain ⟨L_X, hL_X⟩ := hX
  obtain ⟨L_Y, hL_Y⟩ := hY
  obtain ⟨z, hz⟩ := hz
  obtain ⟨e⟩ := Fintype.truncEquivFin k
  let order := List.ofFn e.symm
  have h_order : order.Nodup := List.nodup_ofFn.2 e.symm.injective
  obtain ⟨hg, hcols⟩ := wittTransportOrdered_spec hJ hJ' z hz hL_X hL_Y order h_order h_gram H hH
  exact ⟨_, hg, ext_col fun i ↦ hcols i (List.mem_ofFn.2 ⟨e i, e.symm_apply_apply i⟩)⟩

omit [Fintype k] in
/-- An order listing every column yields the full frame transport. -/
lemma wittTransportOrdered_mul (hJ : Jᴴ = J) (hJ' : IsUnit J) (z : R)
    (hz : IsUnit (z - star z)) {L_X L_Y : Matrix k n R} (hL_X : L_X * X = 1)
    (hL_Y : L_Y * Y = 1) (order : List k) (h_order : order.Nodup) (h_all : ∀ i, i ∈ order)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) :
    (wittTransportOrdered hJ hJ' z hz L_X L_Y order h_gram : Matrix n n R) * X = Y := by
  have h := (wittTransportOrdered_spec hJ hJ' z hz hL_X hL_Y order h_order h_gram ⊤ (by simp)).2
  exact ext_col fun i ↦ h i (h_all i)

/-- **Witt's theorem.** Let `R` be a field with an involution that is not the identity and let `J`
be an invertible hermitian matrix. Left invertible `X`, `Y` with `Xᴴ * J * X = Yᴴ * J * Y` satisfy
`g * X = Y` for some `g` in the unitary group `U J` of the `g` with `gᴴ * J * g = J`.

Known result: Witt's extension theorem for hermitian forms.
For ordered columns with supplied left inverses and a skew element, `wittTransportOrdered_mul`
describes the computed transport. -/
lemma witt (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R} (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (hX : HasLeftInv X) (hY : HasLeftInv Y) (h_gram : Xᴴ * J * X = Yᴴ * J * Y) :
    ∃ g : U J, (g : Matrix n n R) * X = Y :=
  let ⟨g, _, hg⟩ := witt_of_quasiReflection_mem hz hJ hJ' hX hY h_gram ⊤ (by simp)
  ⟨g, hg⟩

end Witt

end UnitaryGroups

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`NumberFields.HasPrimitiveRoot5040`), for the ring `NumberFields.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`NumberFields.exists_fixed_frame_correction`).

* `UnitaryGroups.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `UnitaryGroups.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

section OrthonormalFrame

open Matrix NumberField

namespace UnitaryGroups

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

/-- Integral adelic image of the element with unit skew difference. -/
noncomputable def skewUnitAdele (ζ : 𝓞 E) : Ô E :=
  algebraMap (𝓞 E) (Ô E) (HasPrimitiveRoot5040.skewUnitGenerator ζ)

/-- The skew difference stays a unit in the integral finite adeles. -/
lemma skewUnitAdele_spec {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ 5040) :
    IsUnit (skewUnitAdele ζ - star (skewUnitAdele ζ)) := by
  let z := HasPrimitiveRoot5040.skewUnitGenerator ζ
  have h_star : star (algebraMap (𝓞 E) (Ô E) z) = algebraMap (𝓞 E) (Ô E) (star z) := by
    ext v : 3
    simp
  change IsUnit (algebraMap (𝓞 E) (Ô E) z - star (algebraMap (𝓞 E) (Ô E) z))
  rw [h_star, ← map_sub]
  exact (HasPrimitiveRoot5040.skewUnitGenerator_spec hζ).map _

/-- Reconstruct an orthonormal frame from the correction supplied by the lifting theorem. -/
noncomputable def orthonormalFrameOfCorrection (b W : Matrix n n (Ô E)) : Matrix n n (Ô E) :=
  1 + W * (b - 1)

/-- Let the CM field `E` contain a primitive root of unity of order 5040. An invertible hermitian
matrix `b` over the ring `Ô E` of integral finite adeles has an orthonormal frame `g` that is
congruent to `1` modulo the left ideal generated by `b - 1`. -/
lemma exists_orthonormal_frame_Ô [HasPrimitiveRoot5040 E] {b : Matrix n n (Ô E)}
    (hb_unit : IsUnit b) (hb_herm : bᴴ = b) :
    ∃ g W : Matrix n n (Ô E), g = 1 + W * (b - 1) ∧ gᴴ * b * g = 1 := by
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  have hz := skewUnitAdele_spec hζ.toInteger_isPrimitiveRoot
  obtain ⟨W, -, h_frame⟩ := exists_fixed_frame_correction isProfiniteRing_intAdeles
    isTameAtLevel_one rfl hz (by simp) hb_unit hb_herm rfl
  exact ⟨orthonormalFrameOfCorrection b W, W, rfl, h_frame⟩

end UnitaryGroups

end OrthonormalFrame

section OrthonormalAdelic

open Matrix NumberField

variable {E : Type _} {n : Type _} [Field E] [NumberField E] [Fintype n]
variable [IsCMField E] [HasPrimitiveRoot5040 E]

/-- Package the supplied orthonormal frame as an integral linear automorphism. -/
def UnitaryGroups.orthonormalFrameGL {A : Type*} [CommRing A] [StarRing A] [DecidableEq n]
    (B : GL n A) (g : Matrix n n A) (hg : gᴴ * B.val * g = 1) : GL n A :=
  ⟨g, gᴴ * B.val, mul_eq_one_symm hg, hg⟩

/-- The supplied orthonormal frame remains orthonormal over the finite adeles. -/
lemma UnitaryGroups.orthonormalFrameGL_spec {A : Type*} [CommRing A] [StarRing A] [DecidableEq n]
    (O : Subring A) [StarRing O] (h_star : ∀ x : O, O.subtype (star x) = star (O.subtype x))
    (B : GL n O) (g : Matrix n n O) (hg : gᴴ * B.val * g = 1) :
    let G := GeneralLinearGroup.map O.subtype (orthonormalFrameGL B g hg)
    G ∈ intGL n O ∧ G.valᴴ * B.val.map O.subtype * G.val = 1 := by
  refine ⟨⟨orthonormalFrameGL B g hg, rfl⟩, ?_⟩
  change (g.map O.subtype)ᴴ * B.val.map O.subtype * g.map O.subtype = 1
  rw [← map_conjTranspose_mul_mul O.subtype h_star, hg]
  simp

/-- Let the CM field `E` contain a primitive root of unity of order 5040, and let `Ô E` be its ring
of integral finite adeles. A hermitian matrix `b` with entries in the finite adeles `𝔸f E`, lying in
`GL_n(Ô E)` (`IsUnimodular (Ô E) b`) satisfies `kᴴ b k = 1` for some `k` in `GL_n(Ô E)`.

An adelic variant, over all finite places at once, of the local fact that unimodular hermitian
lattices in the unramified case have orthonormal bases (Kirschmer).
For a supplied orthonormal frame, `orthonormalFrameGL` gives its integral invertible matrix. -/
lemma UnitaryGroups.exists_orthonormal_Ô [DecidableEq n] {b : Matrix n n (𝔸f E)}
    (hb : IsUnimodular (Ô E) b) : ∃ k ∈ intGL n (Ô E), k.valᴴ * b * k.val = 1 := by
  -- `b` comes from an invertible hermitian matrix `B` over the ring `Ô E`, where
  -- `exists_orthonormal_frame_Ô` gives an orthonormal frame.
  obtain ⟨hb_herm, u, hu, rfl⟩ := hb
  obtain ⟨B, rfl⟩ : ∃ B : GL n (Ô E), GeneralLinearGroup.map (Ô E).subtype B = u := hu
  have hB_herm : B.valᴴ = B := by simpa [← ext_iff, Subtype.ext_iff] using hb_herm
  obtain ⟨g, -, -, hg : gᴴ * B * g = 1⟩ := exists_orthonormal_frame_Ô B.isUnit hB_herm
  exact ⟨_, orthonormalFrameGL_spec (Ô E) (by simp) B g hg⟩

/-- Recover the norm unit by inverting the supplied normalizing scalar. -/
def UnitaryGroups.normUnitOfNormalizer {A : Type*} [CommRing A] [StarRing A]
    (u c : A) (hc : star c * u * c = 1) : Aˣ :=
  .mkOfMulEqOne (star c * u) c hc

/-- The recovered unit has the prescribed norm. -/
lemma UnitaryGroups.normUnitOfNormalizer_spec {A : Type*} [CommRing A] [StarRing A]
    (u c : A) (hc : star c * u * c = 1) (hu : star u = u) :
    star (↑(normUnitOfNormalizer u c hc) : A) * ↑(normUnitOfNormalizer u c hc) = u := by
  change star (star c * u) * (star c * u) = u
  rw [star_mul', star_star, hu]
  linear_combination u * hc

/-- Let the CM field `E` contain a primitive root of unity of order 5040. Every
conjugation-invariant finite adele `u` of `E` that is a local unit at every finite place is the norm
`star x * x` of a unit `x` of the ring `Ô E` of integral finite adeles.

Units are norms in unramified extensions of local fields (cf. Jacobowitz, Kirschmer). This is the
quadratic case of conjugation on `E`, at all finite places at once, split places included.
A scalar normalizing the form gives a norm unit by `normUnitOfNormalizer`. -/
lemma UnitaryGroups.exists_unit_star_mul_self_eq {u : 𝔸f E} (hu_star : star u = u)
    (hu_val : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Valued.v (u w) = 1) :
    ∃ x : (Ô E)ˣ, star (x : 𝔸f E) * x = u := by
  -- The case of `1 × 1` matrices of `exists_orthonormal_frame_Ô`: some `c` has
  -- `star c * u * c = 1`, and then `u` is the norm of `c⁻¹ = star c * u`.
  let u' : Ô E := ⟨u, mem_Ô.2 fun w ↦ (hu_val w).le⟩
  have hu'_star : star u' = u' := Subtype.ext (by simpa using hu_star)
  obtain ⟨g, -, -, hg⟩ := exists_orthonormal_frame_Ô
    ((isUnit_Ô.2 hu_val : IsUnit u').map (scalar Unit)) (by simp [hu'_star])
  let c : Ô E := g () ()
  have hc : star c * u' * c = 1 := by simpa [Matrix.mul_apply] using congrFun₂ hg () ()
  exact ⟨normUnitOfNormalizer u' c hc,
    by simpa using congrArg Subtype.val (normUnitOfNormalizer_spec u' c hc hu'_star)⟩

end OrthonormalAdelic

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `NumberFields.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `MatrixAlgebra.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `MatrixAlgebra.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`UnitaryGroups.exists_orthonormal_frame_Ô`).
-/

section WittAdelic

open Matrix NumberField

namespace UnitaryGroups

variable {E n k : Type*} [Field E] [NumberField E] [IsCMField E]
variable [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

/-- Read a matrix with integral entries as a matrix over the subring. -/
def integralMatrixOf {R : Type*} [CommRing R] {O : Subring R}
    (X : Matrix n k R) (hX : IsIntMatrix O X) : Matrix n k O :=
  fun i j ↦ ⟨X i j, hX i j⟩

omit [DecidableEq n] [Fintype k] in
/-- If a supplied left inverse is integral as well, it remains a left inverse over the subring. -/
lemma integralMatrixOf_leftInverse {R : Type*} [CommRing R] {O : Subring R}
    {X : Matrix n k R} {L : Matrix k n R} (hX : IsIntMatrix O X) (hL : IsIntMatrix O L)
    (hLX : L * X = 1) : integralMatrixOf L hL * integralMatrixOf X hX = 1 := by
  apply map_injective O.subtype_injective
  change (integralMatrixOf L hL * integralMatrixOf X hX).map O.subtype =
    (1 : Matrix k k O).map O.subtype
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  exact hLX

open MatrixAlgebra.IsPrimitiveMatrix in
omit [DecidableEq n] [Fintype k] in
/-- A matrix that is primitive over the subring `O` (it and some left inverse have entries in `O`)
comes from a left invertible matrix over the ring `O`. -/
lemma _root_.MatrixAlgebra.IsPrimitiveMatrix.exists_map_subtype_eq {R : Type*} [CommRing R] {O : Subring R}
    {X : Matrix n k R} (h : IsPrimitiveMatrix O X) :
    ∃ Y : Matrix n k O, HasLeftInv Y ∧ Y.map O.subtype = X := by
  obtain ⟨hX, L, hL, hLX⟩ := h
  exact ⟨integralMatrixOf X hX, ⟨integralMatrixOf L hL, integralMatrixOf_leftInverse hX hL hLX⟩, rfl⟩

omit [IsCMField E] in
/-- A square matrix over the ring `Ô E` of integral finite adeles is invertible if its reduction
to the residue field at every finite place is invertible. -/
lemma isUnit_of_forall_isUnit_reduceAt {M : Matrix n n (Ô E)}
    (hM : ∀ w : FinPlace E, IsUnit ((reduceAt w).mapMatrix M)) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_Ô]
  intro w
  have h_ne : reduceAt w M.det ≠ 0 := by
    simpa [RingHom.map_det] using ((isUnit_iff_isUnit_det _).1 (hM w)).ne_zero
  exact (mem_Ô.1 M.det.property w).eq_of_not_lt (by rwa [← reduceAt_eq_zero])

omit [IsCMField E] in
/-- The diagonal matrix that inserts a unit at the places where a Smith entry reduces to zero. -/
noncomputable def smithUnitPatch (d : n → Ô E) : Matrix n n (Ô E) :=
  diagonal fun i ↦ ⟨idem {w : FinPlace E | reduceAt w (d i) = 0}, idem_mem_Ô _⟩

omit [IsCMField E] in
/-- A correction computed from the ordered Smith factors of `a`. -/
noncomputable def unitAddCorrection {r : ℕ} (order : Fin r ≃ n) (a : Matrix n n (Ô E)) :
    Matrix n n (Ô E) :=
  let f := (ValuationPairOps.finAdele (E := E)).top.smithOfEquiv order a
  (f.left.map (⊤ : Subring (Ô E)).subtype).val * smithUnitPatch f.diag *
    (f.right.map (⊤ : Subring (Ô E)).subtype).val

omit [IsCMField E] in
/-- The correction makes the indicated matrix invertible. -/
lemma unitAddCorrection_spec {r : ℕ} (order : Fin r ≃ n) (a x y : Matrix n n (Ô E)) :
    IsUnit (a + (1 - a * x) * unitAddCorrection order a * (1 - y * a)) := by
  classical
  let split := (ValuationPairOps.finAdele (E := E)).top
  let f := split.smithOfEquiv order a
  let p := f.left.map (⊤ : Subring (Ô E)).subtype
  let q := f.right.map (⊤ : Subring (Ô E)).subtype
  let d := f.diag
  set D : Matrix n n (Ô E) := diagonal d
  let ε (i : n) : Ô E := ⟨idem {w : FinPlace E | reduceAt w (d i) = 0}, idem_mem_Ô _⟩
  let e : Matrix n n (Ô E) := diagonal ε
  change IsUnit (a + (1 - a * x) * (p.val * e * q.val) * (1 - y * a))
  have ha : a = p.val * D * q.val := split.smithOfEquiv_spec order a
  rw [ha]
  refine isUnit_of_forall_isUnit_reduceAt fun w ↦ ?_
  set red : Matrix n n (Ô E) →+* Matrix n n (ResField w) := (reduceAt w).mapMatrix (m := n)
  -- modulo `w`, in each diagonal position exactly one of `D` and `e` is non-zero
  have hε_red (i : n) : reduceAt w (ε i) = if reduceAt w (d i) = 0 then 1 else 0 := by
    -- `reduceAt_eq_zero` would rewrite the condition that defines `ε i`
    simp [ε, -reduceAt_eq_zero]
  have hr_diagonal (v : n → Ô E) : red (diagonal v) = diagonal fun i ↦ reduceAt w (v i) :=
    diagonal_map (map_zero _)
  have ⟨D_mul_e, e_mul_D, e_mul_e⟩ : red D * red e = 0 ∧ red e * red D = 0 ∧ red e * red e = red e := by
    simp [D, e, hr_diagonal, hε_red, funext_iff, -reduceAt_eq_zero]
  have d_add_ε (i : n) : reduceAt w (d i) + reduceAt w (ε i) ≠ 0 := by grind [hε_red i]
  have h_add_unit : IsUnit (red D + red e) := by
    simp [D, e, hr_diagonal, isUnit_iff_isUnit_det, Finset.prod_ne_zero_iff, d_add_ε]
  -- these relations show that `D + e` is a two-sided multiple of the matrix modulo `w`
  have h_multiple : red ((1 + D * q * x * p * e) * p⁻¹ *
      (p * D * q + (1 - p * D * q * x) * (p * e * q) * (1 - y * (p * D * q))) *
      (q⁻¹ * (1 + e * q * y * p * D))) = red D + red e := by
    simp [add_assoc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, D_mul_e, e_mul_D, e_mul_e,
      ← mul_assoc (red D) (red e), ← mul_assoc (red e) (red D), ← mul_assoc (red e) (red e)]
  rw [← h_multiple, map_mul, map_mul] at h_add_unit
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h_add_unit)

omit [IsCMField E] in
/-- For square matrices `a`, `x`, `y` over the ring `Ô E` of integral finite adeles of a number
field `E`, there is a matrix `c` such that `a + (1 - a * x) * c * (1 - y * a)` is invertible. -/
lemma exists_isUnit_add_Ô (a x y : Matrix n n (Ô E)) :
    ∃ c : Matrix n n (Ô E), IsUnit (a + (1 - a * x) * c * (1 - y * a)) := by
  refine (Fintype.truncEquivFin n).induction_on fun order ↦ ?_
  exact ⟨_, unitAddCorrection_spec order.symm a x y⟩

/-- The matrix that takes `X` to `Y` and whose adjoint takes `Y` to `X`, computed
from the two supplied left inverses. -/
noncomputable def wittCorrectedMatrix {r : ℕ} (order : Fin r ≃ n)
    (X Y : Matrix n k (Ô E)) (L M : Matrix k n (Ô E)) : Matrix n n (Ô E) :=
  let a₀ := Y * L + Mᴴ * Xᴴ * (1 - X * L)
  a₀ + (1 - a₀ * (Lᴴ * Yᴴ)) * unitAddCorrection order a₀ * (1 - X * M * a₀)

/-- Invertibility and the two actions of the corrected matrix. -/
lemma wittCorrectedMatrix_spec {r : ℕ} (order : Fin r ≃ n) {X Y : Matrix n k (Ô E)}
    {L M : Matrix k n (Ô E)} (hL : L * X = 1) (hM : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    let a := wittCorrectedMatrix order X Y L M
    IsUnit a ∧ a * X = Y ∧ aᴴ * Y = X := by
  -- `a₀` has both properties; it is corrected to a unit by a term that kills `X` and whose
  -- adjoint kills `Y`
  let a₀ : Matrix n n (Ô E) := Y * L + Mᴴ * Xᴴ * (1 - X * L)
  have ⟨ha₀_X, ha₀_Y⟩ : a₀ * X = Y ∧ a₀ᴴ * Y = X := by
    simp [a₀, hL, hM, h_gram, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  let c := unitAddCorrection order a₀
  change IsUnit (a₀ + (1 - a₀ * (Lᴴ * Yᴴ)) * c * (1 - X * M * a₀)) ∧
    (a₀ + (1 - a₀ * (Lᴴ * Yᴴ)) * c * (1 - X * M * a₀)) * X = Y ∧
    (a₀ + (1 - a₀ * (Lᴴ * Yᴴ)) * c * (1 - X * M * a₀))ᴴ * Y = X
  refine ⟨unitAddCorrection_spec order a₀ (Lᴴ * Yᴴ) (X * M), ?_, ?_⟩
  · simp [ha₀_X, hM, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  · simp [ha₀_Y, hL, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]

/-- For left invertible matrices `X`, `Y` over the ring `Ô E` of integral finite adeles of a CM
field `E` with `Xᴴ X = Yᴴ Y`, some invertible `a` sends `X` to `Y` while its adjoint sends `Y`
to `X`. -/
lemma exists_isUnit_mul_eq_and_conjTranspose_mul_eq {X Y : Matrix n k (Ô E)} (hX : HasLeftInv X)
    (hY : HasLeftInv Y) (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ a : Matrix n n (Ô E), IsUnit a ∧ a * X = Y ∧ aᴴ * Y = X := by
  obtain ⟨L, hL : L * X = 1⟩ := hX
  obtain ⟨M, hM : M * Y = 1⟩ := hY
  refine (Fintype.truncEquivFin n).induction_on fun order ↦ ?_
  exact ⟨_, wittCorrectedMatrix_spec order.symm hL hM h_gram⟩

/-- Transport by a corrected matrix followed by an orthonormal frame. -/
noncomputable def adelicWittTransport (a T : Matrix n n (Ô E))
    (hT_frame : Tᴴ * (aᴴ * a) * T = 1) : Gf E n :=
  U.map (Ô E).subtype (by simp) (by simp)
    (U.of isUnit_one (a * T) (by simpa [mul_assoc] using hT_frame))

omit [Fintype k] [DecidableEq k] in
/-- The transport is integral and sends the first frame to the second. -/
lemma adelicWittTransport_spec {a T : Matrix n n (Ô E)} {X Y : Matrix n k (Ô E)}
    (ha_X : a * X = Y) (ha_Y : aᴴ * Y = X) {W : Matrix n n (Ô E)}
    (hT : T = orthonormalFrameOfCorrection (aᴴ * a) W)
    (hT_frame : Tᴴ * (aᴴ * a) * T = 1) :
    let g := adelicWittTransport a T hT_frame
    g ∈ stdLevel E n ∧
      (g : Matrix n n (𝔸f E)) * X.map (Ô E).subtype = Y.map (Ô E).subtype := by
  let u : U (1 : Matrix n n (Ô E)) :=
    U.of isUnit_one (a * T) (by simpa [mul_assoc] using hT_frame)
  refine ⟨⟨u.val, rfl⟩, ?_⟩
  have hT_X : T * X = X := by
    simp [hT, orthonormalFrameOfCorrection, ha_X, ha_Y, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  change (a * T).map (Ô E).subtype * X.map (Ô E).subtype = Y.map (Ô E).subtype
  rw [← Matrix.map_mul, Matrix.mul_assoc, hT_X, ha_X]

/-- Witt's theorem over the ring `Ô E` of integral finite adeles of a CM field `E` that contains a
primitive root of unity of order 5040: two `n × k` matrices `X`, `Y` with entries in `Ô E`, left
inverses over `Ô E` and `Xᴴ X = Yᴴ Y` satisfy `g X = Y` for some `g` in `stdLevel E n`, the group of
`g` in `GL_n(Ô E)` with `gᴴ g = 1`.

An integral variant of Witt's extension theorem for hermitian forms. It treats only the standard
form, not a general invertible hermitian matrix.
The construction `adelicWittTransport` takes a corrected matrix and an orthonormal frame. -/
lemma witt_Ô [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
    (hX : IsPrimitiveMatrix (Ô E) X) (hY : IsPrimitiveMatrix (Ô E) Y) (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ stdLevel E n, (g : Matrix n n (𝔸f E)) * X = Y := by
  -- Over `Ô E`, find an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. Then `aᴴ * a` fixes `X`,
  -- so does its orthonormal frame `T`, and `a * T` is unitary and sends `X` to `Y`.
  obtain ⟨X, hX_inv : HasLeftInv X, rfl⟩ := hX.exists_map_subtype_eq
  obtain ⟨Y, hY_inv : HasLeftInv Y, rfl⟩ := hY.exists_map_subtype_eq
  have h_gram' : Xᴴ * X = Yᴴ * Y := by simpa [← ext_iff, mul_apply, Subtype.ext_iff] using h_gram
  obtain ⟨L, hL⟩ := hX_inv
  obtain ⟨M, hM⟩ := hY_inv
  obtain ⟨order⟩ := Fintype.truncEquivFin n
  let a := wittCorrectedMatrix order.symm X Y L M
  have h_a : IsUnit a ∧ a * X = Y ∧ aᴴ * Y = X :=
    wittCorrectedMatrix_spec order.symm hL hM h_gram'
  obtain ⟨ha_unit, ha_X, ha_Y⟩ := h_a
  obtain ⟨T, W, hT, hT_frame⟩ :=
    exists_orthonormal_frame_Ô (b := aᴴ * a) (by simp [isUnit_conjTranspose, ha_unit]) (by simp)
  exact ⟨adelicWittTransport a T hT_frame, adelicWittTransport_spec ha_X ha_Y hT hT_frame⟩

/-- Witt's theorem for orthonormal frames over the ring `Ô E` of integral finite adeles of a CM
field `E` that contains a primitive root of unity of order 5040: if the matrices `X` and `Y` over
the finite adeles `𝔸f E` have entries in `Ô E` and Gram matrix `1` for the hermitian form with
matrix `1`, then `g * X = Y` for some `g` in `stdLevel E n`, the group of `g` in `GL_n(Ô E)` with
`gᴴ g = 1`.
With a corrected matrix and an orthonormal frame, `adelicWittTransport` gives the transport. -/
lemma witt_Ô_of_orthonormal [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
    (hX_gram : Xᴴ * (1 : Matrix n n (𝔸f E)) * X = 1)
    (hY_gram : Yᴴ * (1 : Matrix n n (𝔸f E)) * Y = 1)
    (hX_int : IsIntMatrix (Ô E) X) (hY_int : IsIntMatrix (Ô E) Y) :
    ∃ g ∈ stdLevel E n, (g : Matrix n n (𝔸f E)) * X = Y := by
  rw [Matrix.mul_one] at hX_gram hY_gram
  have h_prim {Z : Matrix n k (𝔸f E)} (h_int : IsIntMatrix (Ô E) Z) (h_gram : Zᴴ * Z = 1) :
      IsPrimitiveMatrix (Ô E) Z :=
    ⟨h_int, Zᴴ, fun i j ↦ star_mem_Ô (h_int j i), h_gram⟩
  exact witt_Ô (h_prim hX_int hX_gram) (h_prim hY_int hY_gram) (hX_gram.trans hY_gram.symm)

end UnitaryGroups

end WittAdelic

/-!
## The unipotent Bessel group acting on the frame

The basis indices `MatrixAlgebra.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `UnitaryGroups.eq_one_of_mem_besselU_of_fix`: an element of `MatrixAlgebra.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

namespace UnitaryGroups

section FrameAction

open Matrix Fin Sum Function BesselIndex

variable {A : Type*} [CommRing A] {𝔰 : Shape}
variable {T : 𝔰.Form A} [StarRing A]
variable {x x' γ : T.G}

@[simp]
lemma besselFrame_castSucc (a : Fin 𝔰.ϱ) : 𝔰.besselFrame (castSucc a) = inl a := by
  simp [besselFrame]

@[simp]
lemma besselFrame_top : 𝔰.besselFrame 𝔰.top = 𝔰.z := by simp [besselFrame]

/-- The vector in position `a` of the frame (e₁, …, e_ϱ, z) has level `a`, where `level` is the
grading of the basis indices for which `MatrixAlgebra.Shape.Form.besselU` is block unitriangular. -/
lemma level_besselFrame (a : Fin (𝔰.ϱ + 1)) : level (𝔰.besselFrame a) = a := by
  induction a using lastCases <;> simp [level]

lemma besselFrame_injective : 𝔰.besselFrame.Injective := by simp [Injective, forall_fin_succ']

/-- For the grading `level` of the basis indices, for which `besselU` is block unitriangular, the
middle indices (of level ϱ) and those of e*₁, …, e*_ϱ (of level 2ϱ − a in position `a`) have level
at least ϱ. -/
lemma le_level_inr (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : 𝔰.ϱ ≤ level (inr i : 𝔰.BesselIndex) := by
  cases i with
  | inl i => simp [level]
  | inr a =>
    change 𝔰.ϱ ≤ 2 * 𝔰.ϱ - a
    omega

/-- An element `x` of the block unitriangular group `MatrixAlgebra.Shape.Form.besselU` acts on the frame
(e₁, …, e_ϱ, z) by an upper unitriangular matrix: `frameMatrix x`, the submatrix of `x` on the
frame, agrees with the identity on and below the diagonal. -/
lemma frameMatrix_unitriangular (hx : x ∈ T.besselU) (a b : Fin (𝔰.ϱ + 1)) (hba : b ≤ a) :
    frameMatrix x a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A) a b := by
  simpa [frameMatrix, Matrix.one_apply, besselFrame_injective.eq_iff] using
    mem_besselU.1 hx (𝔰.besselFrame a) (𝔰.besselFrame b) (by simpa [level_besselFrame] using hba)

/-- An element of the unitary group `T.G` lies in `besselU0`, the elements of the block
unitriangular group `besselU` that fix each vector of the frame (e₁, …, e_ϱ, z), iff it lies in
`besselU` and its submatrix on the frame is the identity. -/
lemma mem_besselU0_iff : x ∈ T.besselU0 ↔ x ∈ T.besselU ∧ frameMatrix x = 1 := by
  let g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := x
  have h_fixer : x ∈ T.besselFixer ↔ ∀ (i : 𝔰.BesselIndex) (b : Fin (𝔰.ϱ + 1)),
      g i (𝔰.besselFrame b) = if i = 𝔰.besselFrame b then 1 else 0 := by
    simp [g, besselFixer, Subgroup.mem_subgroupOf, Matrix.one_apply]
  have h_frame : frameMatrix x = 1 ↔ ∀ a b : Fin (𝔰.ϱ + 1),
      g (𝔰.besselFrame a) (𝔰.besselFrame b) = if a = b then 1 else 0 := by
    simp [g, ← ext_iff, frameMatrix, Matrix.one_apply]
  rw [besselU0, Subgroup.mem_inf, h_fixer, h_frame, and_congr_right_iff]
  refine fun hx ↦ ⟨fun h a b ↦ ?_, fun h i b ↦ ?_⟩
  · simpa [besselFrame_injective.eq_iff] using h (𝔰.besselFrame a) b
  cases i with
  | inl a => simpa [← besselFrame_castSucc, besselFrame_injective.eq_iff] using h (castSucc a) b
  | inr i =>
    have h_level : level (𝔰.besselFrame b) ≤ level (inr i : 𝔰.BesselIndex) :=
      (level_besselFrame b).trans_le (b.is_le.trans (le_level_inr i))
    simpa [g, Matrix.one_apply] using mem_besselU.1 hx _ _ h_level

/-- Let `T.G` be the unitary group of the split form `T.splitGram` on the basis e₁, …, e_ϱ, x_i
(i ∈ κ), z, e*₁, …, e*_ϱ, indexed by `𝔰.BesselIndex`. Let `x'` lie in the Bessel unipotent group
`T.besselU` of isometries that are block upper unitriangular for the levels, with identity middle
block. In the middle rows and the rows e*₁, …, e*_ϱ (the rows `inr i`), and in every column other
than those of e*₁, …, e*_ϱ (the indices `eStar a`), the entries of `x'` are those of the identity
matrix. -/
lemma apply_inr_of_mem_besselU (hx' : x' ∈ T.besselU) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ)
    (j : 𝔰.BesselIndex) (hj : ∀ a : Fin 𝔰.ϱ, j ≠ eStar a) :
    (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (inr i) j = if inr i = j then 1 else 0 := by
  have h_level : level j ≤ 𝔰.ϱ := by
    rcases j with a | c | a <;> simp_all [level]
  simpa [Matrix.one_apply] using mem_besselU.1 hx' (inr i) j (h_level.trans (le_level_inr i))

/-- Let `besselU` be the group of isometries of the split form `splitGram T` that are block upper
unitriangular. The form is taken on the basis e₁, …, e_ϱ, x_i, z, e*₁, …, e*_ϱ (`BesselIndex`), with
`T` its Gram matrix on X₀ ⊕ ⟨z⟩, where X₀ is spanned by the x_i (i ∈ κ). An element `x'` of
`besselU` is 1 if it fixes ϱ vectors (the columns of `B`) whose coordinates at e*₁, …, e*_ϱ (the
last block of rows, `B.toRows₂.toRows₂`) form the identity matrix. -/
lemma eq_one_of_mem_besselU_of_fix (hx' : x' ∈ T.besselU) {B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) A}
    (h_fix : (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) * B = B)
    (hB : B.toRows₂.toRows₂ = 1) : x' = 1 := by
  -- The rows `inr i` of `x'` are those of `1`, by `apply_inr_of_mem_besselU` and, in the columns
  -- `eStar b`, by `h_fix` and `hB`. The isometry equation in the row `eStar a` then gives the row
  -- `inl a` outside these columns, and `h_fix` gives the remaining entries.
  set g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := ↑x'
  have hB_star (a b : Fin 𝔰.ϱ) : B (eStar a) b = if a = b then 1 else 0 := congrFun₂ hB a b
  have h_row (i : 𝔰.BesselIndex)
      (hi : ∀ j : 𝔰.BesselIndex, (∀ a : Fin 𝔰.ϱ, j ≠ eStar a) → g i j = if i = j then 1 else 0)
      (j : 𝔰.BesselIndex) : g i j = if i = j then 1 else 0 := by
    by_cases! hj : ∀ a : Fin 𝔰.ϱ, j ≠ eStar a
    · exact hi j hj
    obtain ⟨b, rfl⟩ := hj
    have h_zero : (g - 1) * B = 0 := by simp [Matrix.sub_mul, h_fix]
    simpa [Matrix.mul_apply, Matrix.one_apply, hi, hB_star, sub_eq_zero] using congrFun₂ h_zero i b
  have h_inr (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
      g (inr i) j = if inr i = j then 1 else 0 :=
    h_row (inr i) (apply_inr_of_mem_besselU hx' i) j
  have h_inl (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) : g (inl a) j = if inl a = j then 1 else 0 := by
    refine h_row (inl a) (fun l hl ↦ ?_) j
    have h_isometry : (gᴴ * T.splitGram * g) (eStar a) l = T.splitGram (eStar a) l :=
      congrFun₂ x'.property (eStar a) l
    obtain b | c | b := l
    case inr.inr => exact absurd rfl (hl b)
    all_goals
      simpa [splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star, h_inr] using h_isometry
  refine Subtype.ext (Units.ext ?_)
  ext (a | i) j
  exacts [h_inl a j, h_inr i j]

/-- An element `x'` of the block unitriangular group `MatrixAlgebra.Shape.Form.besselU` maps the frame
(e₁, …, e_ϱ, z) into its span. So the frame columns of `M * x'` are those of `M` times
`frameMatrix x'`, the submatrix of `x'` on the frame. The rows of `M` are indexed by an arbitrary
type `m`, and `e : n → m` selects any family of them. -/
lemma submatrix_mul_besselFrame {m n : Type*} (hx' : x' ∈ T.besselU)
    (M : Matrix m 𝔰.BesselIndex A) (e : n → m) :
    (M * (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)).submatrix e 𝔰.besselFrame =
      M.submatrix e 𝔰.besselFrame * frameMatrix x' := by
  -- The rows `inr i` of `x'` vanish in the frame columns, except for a `1` at `𝔰.z`.
  ext i b
  induction b using lastCases <;>
    simp [sum_univ_castSucc, apply_inr_of_mem_besselU hx', Matrix.mul_apply, frameMatrix]

/-- The submatrix on the frame (e₁, …, e_ϱ, z) is multiplicative when the right factor lies in the
block unitriangular group `MatrixAlgebra.Shape.Form.besselU`. -/
lemma frameMatrix_mul (hx' : x' ∈ T.besselU) :
    frameMatrix (x * x') = frameMatrix x * frameMatrix x' := by
  simpa [frameMatrix] using
    submatrix_mul_besselFrame hx' (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) 𝔰.besselFrame

/-- Let `Z(γ) = T.frameGram γ` be the matrix of the products `h(f_j, γ f_l)` for the frame
`f = (e₁, …, e_ϱ, z)` and the split form `h` with middle block `T`, whose unitary group is `T.G`.
Suppose `x`, `x'` lie in the Bessel unipotent group `T.besselU`, the isometries that are block upper
unitriangular with identity middle block. If `m = frameMatrix x` and `m' = frameMatrix x'` are their
submatrices on the frame, then `Z(x'⁻¹ γ x) = m'ᴴ Z(γ) m`. -/
lemma frameGram_inv_mul_mul (hx' : x' ∈ T.besselU) (hx : x ∈ T.besselU) :
    T.frameGram (x'⁻¹ * γ * x).val = (frameMatrix x')ᴴ * T.frameGram γ * frameMatrix x := by
  -- With `J = T.splitGram` we have `J x'⁻¹ = x'ᴴ J`. The factor `x` splits off on the right by
  -- `submatrix_mul_besselFrame`, and `x'ᴴ` on the left by its conjugate transpose.
  let c : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := γ
  have h_left : ((x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)ᴴ * T.splitGram * c).submatrix
      𝔰.besselFrame 𝔰.besselFrame = (frameMatrix x')ᴴ * T.frameGram γ := by
    simpa [c, ← mul_assoc, frameGram] using
      congrArg conjTranspose (submatrix_mul_besselFrame hx' (T.splitGram * c)ᴴ 𝔰.besselFrame)
  rw [← h_left, ← submatrix_mul_besselFrame hx, ← U.form_mul_inv_eq]
  simp [c, frameGram, mul_assoc]

end FrameAction

end UnitaryGroups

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
@[simp]
lemma Filling.frameGram_inv [h : Floors.IsHermitianUnit T.splitGram] :
    T.frameGram ↑γ⁻¹ = (T.frameGram γ)ᴴ := by
  -- `J γ⁻¹ = γᴴ J` for unitary `γ`, and `J` is hermitian.
  simp [h.conjTranspose_eq, ← U.form_mul_inv_eq, frameGram]

omit [StarRing A] in
/-- Cramer's rule for the last basis vector: for an `(m + 1) × (m + 1)` matrix `Z` over a
commutative ring, some `y` has `Z y = det Z` times the last basis vector, and the last coordinate
of `y` is the leading `m × m` minor of `Z`. -/
lemma exists_mulVec_eq_single_det {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    ∃ y : Fin (m + 1) → A,
      Z *ᵥ y = Pi.single (last m) Z.det ∧ y (last m) = leadingMinor Z (last m).castSucc := by
  -- Take the last column of the adjugate; its last entry is the cofactor of the corner entry.
  refine ⟨Z.adjugate.col (last m), funext fun i ↦ ?_, ?_⟩
  · change (Z * Z.adjugate) i (last m) = (Pi.single (last m) Z.det : Fin (m + 1) → A) i
    simp [mul_adjugate, Matrix.one_apply, Pi.single_apply]
  · change Z.adjugate (last m) (last m) = (Z.submatrix castSucc castSucc).det
    simp [adjugate_fin_succ_eq_det_submatrix]

end UnitaryGroups

end EichlerMaps
