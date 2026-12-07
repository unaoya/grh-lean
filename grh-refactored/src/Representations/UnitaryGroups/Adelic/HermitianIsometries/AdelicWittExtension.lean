module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleIdempotents
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
public import Foundations.LinearAlgebra.General.Groups.BesselGroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralOrthonormalFrames

/-!
# Witt extension over integral finite adeles

Primitive frames with the same Gram matrix differ by an integral unitary element.
The frame coordinates also describe the action of the unipotent Bessel group.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

namespace MatrixAlgebra.IsPrimitiveMatrix
end MatrixAlgebra.IsPrimitiveMatrix

@[expose] public section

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

omit [Fintype k] in
/-- Witt's theorem over the ring `Ô E` of integral finite adeles of a CM field `E` that contains a
primitive root of unity of order 5040: two `n × k` matrices `X`, `Y` with entries in `Ô E`, left
inverses over `Ô E` and `Xᴴ X = Yᴴ Y` satisfy `g X = Y` for some `g` in `stdLevel E n`, the group of
`g` in `GL_n(Ô E)` with `gᴴ g = 1`.

An integral variant of Witt's extension theorem for hermitian forms. It treats only the standard
form, not a general invertible hermitian matrix.
The construction `adelicWittTransport` takes a corrected matrix and an orthonormal frame. -/
lemma witt_Ô [Finite k] [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
    (hX : IsPrimitiveMatrix (Ô E) X) (hY : IsPrimitiveMatrix (Ô E) Y) (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ stdLevel E n, (g : Matrix n n (𝔸f E)) * X = Y := by
  let _ : Fintype k := Fintype.ofFinite k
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

omit [Fintype k] in
/-- Witt's theorem for orthonormal frames over the ring `Ô E` of integral finite adeles of a CM
field `E` that contains a primitive root of unity of order 5040: if the matrices `X` and `Y` over
the finite adeles `𝔸f E` have entries in `Ô E` and Gram matrix `1` for the hermitian form with
matrix `1`, then `g * X = Y` for some `g` in `stdLevel E n`, the group of `g` in `GL_n(Ô E)` with
`gᴴ g = 1`.
With a corrected matrix and an orthonormal frame, `adelicWittTransport` gives the transport. -/
lemma witt_Ô_of_orthonormal [Finite k] [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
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
