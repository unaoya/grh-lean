module

public import KeyTheorems.PoincareMap.Terms.Cells.Link
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Gram forms and lattice coordinates for a frame link

The link is isotropic for the difference of the middle Gram forms.
A positive form on pairs of middle coordinates controls the Gram
determinants of the linked lattices and their lifts.

## Relation to the literature

Source: new. Part of the description of the terms of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

/-!
## Forms on pairs of middle coordinates, lifts, and isotropy of the link

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (`MatrixAlgebra.Shape.BesselIndex`) and Gram matrix
`PoincareMap.BesselSeriesData.ratGram`: `ϱ` hyperbolic pairs around the middle block
`T = S.ratMiddle E = diag(1, -N)`.

* `PoincareMap.BesselSeriesData.dotProduct_positivePairGram_mulVec`: `positivePairGram` is the mean of the products of the two
  images in `X₀ ⊥ E z⁺`, where `z⁺` has norm `N`. On the link it is the form of `X₀ ⊥ E z⁺` on the
  first image, that under `linkSource` (`PoincareMap.BesselSeriesData.positivePairGram_form_of_mem_link`).
* `PoincareMap.linkMatrix` is the map to pairs; `PoincareMap.BesselSeriesData.gram_linkMatrix_mul` expresses forms on pairs
  through `PoincareMap.BesselSeriesData.ratGram`.
-/

section LinkLifts

open Matrix Module ComplexOrder Fintype RingHom Finset Algebra

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {σ τ : Type}

/-- Liouville inequality for Gram determinants, over a CM field `E` that contains a primitive root
of unity of order `5040`. Let `Q` be positive definite at each infinite place `w`, after mapping its
entries by the complex embedding `Φ w` chosen for `w`. Let `det (aᴴ Q b) ≠ 0`, and let `v`, `v'` be
invertible finite adelic matrices. Write `Nm` for the norm to `ℚ` and `[δ]` for the generalised
index `genIndex δ` of a finite adele `δ`. This is the inverse of the factor by which multiplication
by `δ` scales Haar measure if `δ` is a unit, and `0` otherwise. If `0 ≤ x ≤ [det(vᴴ aᴴ Q b v')]`,
then `x² ≤ [det v]² · |Nm det(aᴴ Q a)| · |Nm det(bᴴ Q b)| · [det v']²`. -/
lemma liouville_gram [Fintype σ] [Fintype τ]
    [DecidableEq σ] [HasPrimitiveRoot5040 E] {Q : Matrix τ τ E}
    (hQ : ∀ w : NumberField.InfinitePlace E, (Q.map (Φ w)).PosDef) (a b : Matrix τ σ E)
    (v v' : GL σ (𝔸f E)) (h_det : (aᴴ * Q * b).det ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (h_index :
      let δ : 𝔸f E := (v.valᴴ * (finAdeleMatrix (aᴴ * Q * b) * v'.val)).det
      IsUnit δ → x ≤ genIndex δ) :
    x ^ 2 ≤ genIndex v.val.det ^ 2 *
        (|↑(Algebra.norm ℚ (aᴴ * Q * a).det)| * |↑(Algebra.norm ℚ (bᴴ * Q * b).det)| *
          genIndex v'.val.det ^ 2) := by
  -- Cauchy–Schwarz for the Gram matrix of `(a | b)` at each infinite place `w`; the norm |N z| is
  -- the product of the ‖Φ w z‖².
  have h_place (w : NumberField.InfinitePlace E) :
      ‖Φ w (aᴴ * Q * b).det‖ ^ 2 ≤ ‖Φ w (aᴴ * Q * a).det‖ * ‖Φ w (bᴴ * Q * b).det‖ := by
    have h_gram := (hQ w).posSemidef.conjTranspose_mul_mul_same ((a.fromCols b).map (Φ w))
    rw [← fromBlocks_toBlocks (_ * _)] at h_gram
    simpa [map_conjTranspose, map_det] using! norm_det_sq_le_of_posSemidef h_gram
  have h_norm : |↑(norm ℚ (aᴴ * Q * b).det)| ^ 2 ≤
      |(norm ℚ (aᴴ * Q * a).det : ℝ)| * |↑(norm ℚ (bᴴ * Q * b).det)| := by
    simp only [abs_norm_eq_prod_norm_sq, ← prod_pow, ← prod_mul_distrib, ← mul_pow]
    grw [h_place]
  -- The generalised index of the pairing determinant is `[det v] * |Nm det (aᴴ Q b)| * [det v']`.
  have h_le :
      x ≤ genIndex v.val.det * (|↑(norm ℚ (aᴴ * Q * b).det)| * genIndex v'.val.det) := by
    simpa [h_det, ← mapMatrix_apply, ← map_det] using h_index
  grw [h_le, mul_pow, mul_pow, h_norm]

/-- Write `h` for the form `S.ratGram` and `T` for its middle block `S.ratMiddle E`. Let the columns
of `t` be orthogonal to `A` and `γ A`, and those of `t'` to `A` and `γ' A`. Then the pairs
`linkMatrix γ * t` and `linkMatrix γ' * t'` have, for the form `diag(a T, -b T)`, the product
`a h(t, t') - b h(t, γ γ'⁻¹ t')`. -/
lemma gram_linkMatrix_mul {S : BesselSeriesData E 𝔰} {γ γ' : S.G E} {t : Matrix 𝔰.BesselIndex σ E}
    {t' : Matrix 𝔰.BesselIndex τ E} (ht : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0)
    (ht' : (isotropicFramePair γ')ᴴ * S.ratGram * t' = 0) (a b : E) :
    (linkMatrix γ * t)ᴴ * (a • S.ratMiddle E).fromBlocks 0 0 (-b • S.ratMiddle E) *
        (linkMatrix γ' * t') =
      a • (tᴴ * S.ratGram * t') - b • (tᴴ * S.ratGram * ((γ * γ'⁻¹).val.val * t')) := by
  -- Entry by entry. The columns `x` of `t` and `y` of `t'` have vanishing `eStar` coordinates, as
  -- do `γ⁻¹ x` and `γ'⁻¹ y`; on such vectors the form `S.ratGram` is `S.ratMiddle E` on the middle
  -- coordinates.
  ext i j
  let x : 𝔰.BesselIndex → E := t.col i
  let y : 𝔰.BesselIndex → E := t'.col j
  obtain ⟨hx, hγx⟩ :
      (∀ l : Fin 𝔰.ϱ, x (eStar l) = 0) ∧ ∀ l : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ x) (eStar l) = 0 :=
    orthogonal_isotropicFramePair_iff.1 (congrFun (congrArg transpose ht) i)
  obtain ⟨hy, hγy⟩ :
      (∀ l : Fin 𝔰.ϱ, y (eStar l) = 0) ∧ ∀ l : Fin 𝔰.ϱ, (γ'⁻¹.val.val *ᵥ y) (eStar l) = 0 :=
    orthogonal_isotropicFramePair_iff.1 (congrFun (congrArg transpose ht') j)
  change star (linkMatrix γ *ᵥ x) ᵥ* (a • S.ratMiddle E).fromBlocks 0 0 (-b • S.ratMiddle E) ⬝ᵥ
      linkMatrix γ' *ᵥ y =
    a * star x ᵥ* S.ratGram ⬝ᵥ y - b * star x ᵥ* S.ratGram ⬝ᵥ (γ * γ'⁻¹).val.val *ᵥ y
  -- in the last term apply the isometry `γ⁻¹` to both vectors first
  have h_move : γ⁻¹.val.val *ᵥ ((γ * γ'⁻¹).val.val *ᵥ y) = γ'⁻¹.val.val *ᵥ y := by
    simp [mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
    ← U.form_mulVec_mulVec γ⁻¹ x ((γ * γ'⁻¹).val.val *ᵥ y), h_move,
    ratGram_form_of_eStar_eq_zero hx hy, ratGram_form_of_eStar_eq_zero hγx hγy]
  simp [linkMatrix_mulVec, fromBlocks_mulVec, smul_mulVec, neg_mulVec, dotProduct, mul_sum,
    sub_eq_add_neg, mul_add, mul_left_comm]

/-- Let `A` be the isotropic span of the basis vectors `e₁, …, e_ϱ`. The link of `γ` is the space of
the pairs of middle coordinates (those in `X₀ ⊕ E z`) of `t` and `γ⁻¹ t`, for `t` orthogonal to `A`
and `γ A`. Two matrices `v`, `u` with columns in the link are orthogonal for the form
`S.linkForm = diag(T, -T)`, where `T = S.ratMiddle E` is the Gram matrix of `X₀ ⊕ E z`. -/
lemma gram_linkForm_eq_zero_of_le_link [Fintype τ] {S : BesselSeriesData E 𝔰} {γ : S.G E}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} [Fintype σ]
    {u : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E}
    (hv : colSpan v ≤ link γ) (hu : colSpan u ≤ link γ) : vᴴ * S.linkForm * u = 0 := by
  classical
  -- each entry pairs a column of `v` with a column of `u`, and both lie in the link
  rw [Matrix.mul_assoc]
  ext i j
  have huj : u.col j ∈ link γ := hu ⟨Pi.single j 1, u.mulVec_single_one j⟩
  have hvi : v.col i ∈ link γ := hv ⟨Pi.single i 1, v.mulVec_single_one i⟩
  change star (v.col i) ⬝ᵥ S.linkForm *ᵥ u.col j = 0
  exact mem_link_iff_orthogonal.1 huj _ hvi

variable [Fintype τ] [DecidableEq τ] (S : BesselSeriesData E 𝔰) (c : S.Classes) {c' : S.Classes} {γ : S.G E}
  (t : Matrix 𝔰.BesselIndex σ E) (t' : Matrix 𝔰.BesselIndex τ E)
  (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E)

/-- The matrix `½·diag(T, T) + N⁻¹·L* L` on two copies of `X₀ ⊕ E z`, where `T = S.ratMiddle E`,
the two rows `L = zRowBlockDiagonal T` are the `z`-row of `T` in either copy, and `*` is the
conjugate transpose. The name `linkMetric` referred to the restriction of this form to the link. -/
def positivePairGram : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) E :=
  (2⁻¹ : E) • (S.ratMiddle E).fromBlocks 0 0 (S.ratMiddle E) +
    (S.N : E)⁻¹ • ((zRowBlockDiagonal (S.ratMiddle E))ᴴ * zRowBlockDiagonal (S.ratMiddle E))

/-- The number `|Nm det(vᴴ Q v)| · [det e]²`, with `Nm` the norm to `ℚ`, `[·]` the generalised
index and `Q = S.positivePairGram`: the squared discriminant of the lattice with adelic basis `v e`. -/
def linkDiscSq (e : GL τ (𝔸f E)) : ℝ :=
  |↑(Algebra.norm ℚ (vᴴ * S.positivePairGram * v).det)| * genIndex e.val.det ^ 2

variable {S} (γ) {R : Type*} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G)

/-- Let `T` be a Gram matrix on the middle coordinates and `k` an isometry of `T.splitGram`, the
form made of `ϱ` hyperbolic pairs around `T`. For every vector `t`, its products with `z` and with
`k z` are obtained from its image under `linkMatrix k` by `zRowBlockDiagonal T`, the block diagonal
matrix with two copies of the `z`-row of `T`. -/
lemma framePair_last_eq_zRowBlockDiagonal_mul :
    ((framePair k).submatrix id
        (Sum.map (fun _ : Unit ↦ 𝔰.top) fun _ : Unit ↦ 𝔰.top))ᴴ * T.splitGram =
      zRowBlockDiagonal T * linkMatrix k := by
  -- The `z`-row of `T.splitGram * g` only sees the middle rows of `g`. The first row of the claim
  -- is the case `g = 1`, the second the case `g = k⁻¹`, by unitarity.
  have h_row (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (l : 𝔰.BesselIndex) :
      (T.splitGram * g) (𝔰.besselFrame 𝔰.top) l = (T.toRows₂ * g.toRows₂.toRows₁) () l := by
    simp [splitGram, Matrix.mul_apply]
  ext (i | i) l
  · simpa [Matrix.mul_apply, Matrix.one_apply, linkMatrix] using h_row 1 l
  · have h_inv := h_row k⁻¹.val.val l
    rw [U.form_mul_inv_eq k] at h_inv
    simpa [Matrix.mul_apply, linkMatrix] using h_inv

/-- The change to lattice coordinates `S.classCoord c` fixes the isotropic coordinates, and on the
middle ones its columns are those of `S.classCoordX₀ c` and the vector `z`. -/
lemma classCoord_eq_fromBlocks :
    S.classCoord c =
      fromBlocks 1 0 0 (((S.classCoordX₀ c).fromCols (fromRows 0 1)).fromBlocks 0 0 1) := by
  simp [classCoordX₀, classCoord, classBasis, toBesselH, besselLatticeBasis, fromBlocks_multiply,
    fromCols_mul_fromBlocks]

/-- The columns of `m` are the images under `linkMatrix γ` of vectors of the lattice `h_c Λ₀`
(the vectors with integral `S.classCoord c`-coordinates) that are adelic combinations of rational
vectors orthogonal to `A` and `γ A`.
The name `HasIntegralLifts` referred to lifts in the integral class lattice. -/
def HasIntegralOrthogonalLinkLifts (m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)) : Prop :=
  ∃ ρ : Type, ∃ (_ : Fintype ρ) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)),
    (isotropicFramePair γ)ᴴ * S.ratGram * t = 0 ∧
    IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w) ∧
    finAdeleMatrix (linkMatrix γ * t) * w = m

/-! ### Products in the coordinates of the lattice -/

/-- The basis `x_i` of `X₀`, written in the lattice coordinates of `c` (the columns of
`S.classCoordX₀ c`), is orthonormal for the middle Gram matrix `S.latticeMiddle` of the lattice. -/
lemma gram_classCoordX₀ : (S.classCoordX₀ c)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c = 1 := by
  -- the block of `classCoord_conj_splitGram` with rows and columns `𝔰.indexX₀`
  simpa [classCoord_eq_fromBlocks, splitGram, fromBlocks_conjTranspose, fromBlocks_multiply] using!
    congrArg (submatrix · 𝔰.indexX₀ 𝔰.indexX₀) (classCoord_conj_splitGram c)

/-- Products of columns integral in the coordinates of a class lattice are algebraic
integers. The change to class coordinates carries the standard form on `X₀` to the middle
Gram form of the lattice. -/
lemma isIntegral_conjTranspose_mul_of_classCoords {c : S.Classes} {ι : Type}
    {q q' : Matrix 𝔰.κ ι E}
    (hq : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q))
    (hq' : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q')) (i i' : ι) :
    IsIntegral ℤ ((qᴴ * q') i i') := by
  have h_gram : (S.classCoordX₀ c * finAdeleMatrix q)ᴴ * S.latticeMiddle (𝔸f E) *
      (S.classCoordX₀ c * finAdeleMatrix q') = finAdeleMatrix (qᴴ * q') := calc
    _ = (finAdeleMatrix q)ᴴ * ((S.classCoordX₀ c)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) *
        finAdeleMatrix q' := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = finAdeleMatrix (qᴴ * q') := by
      rw [gram_classCoordX₀, Matrix.mul_one, ← finAdeleMatrix_conjTranspose, ← Matrix.map_mul]
  have h_int : ((S.classCoordX₀ c * finAdeleMatrix q)ᴴ * S.latticeMiddle (𝔸f E) *
      (S.classCoordX₀ c * finAdeleMatrix q')) i i' ∈ Ô E :=
    (hq.conjTranspose.mul S.isUnimodular_latticeMiddle.isIntMatrix).mul hq' i i'
  rw [h_gram] at h_int
  exact algebraMap_mem_Ô.1 h_int

omit [Fintype τ] [DecidableEq τ] in
/-- The products of rational vectors `t`, `t'` for the form `S.ratGram` can be computed in the
lattice coordinates `S.classCoord c` of a class `c`, with the Gram matrix of `S.latticeMiddle`. -/
lemma classCoord_gram :
    (S.classCoord c * finAdeleMatrix t)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
        (S.classCoord c * finAdeleMatrix t') =
      finAdeleMatrix (tᴴ * S.ratGram * t') := by
  simp [map_splitGram_ratMiddle, ← classCoord_conj_splitGram c, Matrix.mul_assoc,
    finAdeleMatrix_conjTranspose]

variable [Fintype σ] {c γ v t t' k}

/-- The form `S.positivePairGram` is half the orthogonal sum of two copies of `S.positiveMiddleGram`, the
Gram matrix `diag(1, N)` of the space `X₀ ⊥ E z⁺`, in which `z⁺` has norm `N`. -/
lemma positivePairGram_eq_smul_fromBlocks :
    S.positivePairGram = (2⁻¹ : E) • fromBlocks S.positiveMiddleGram 0 0 S.positiveMiddleGram := by
  have hN : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  -- the sixteen blocks of entries are computed in the same way
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [positivePairGram, positiveMiddleGram, Shape.middleGram, Matrix.mul_apply, diagonal_apply,
      Matrix.one_apply, hN] <;>
    ring

/-- `S.positivePairGram` is positive definite at every complex embedding `Φ w` of the CM type. -/
lemma positivePairGram_posDef (w : NumberField.InfinitePlace E) : (S.positivePairGram.map (Φ w)).PosDef := by
  -- it is diagonal with the entries `1/2` on `X₀` and `N/2` at `z`
  rw [positivePairGram_eq_smul_fromBlocks, positiveMiddleGram, fromBlocks_diagonal, ← diagonal_smul,
    diagonal_map (map_zero _), posDef_diagonal_iff]
  rintro ((i | i) | (i | i)) <;> simp [map_ofNat, S.N_prime.pos]

open Sum in
/-- Let `X₀ ⊥ E z⁺` be the space of middle coordinates with the Gram matrix
`S.positiveMiddleGram = diag(1, N)`. Its last basis vector `z⁺` has norm `N = S.N`, the prime of the
filling `S`. Let `p`, `q` be pairs of middle coordinate vectors, indexed by
`𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex`. The form `positivePairGram` on `p`, `q` is the mean of the products in
this space of their two images under `linkSource` and under `linkTarget`. `linkSource` takes the
`X₀`-part of the first member and the `z`-coordinate of the second; `linkTarget` does the same with
the members exchanged. -/
lemma dotProduct_positivePairGram_mulVec (p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) :
    star p ⬝ᵥ S.positivePairGram *ᵥ q =
      2⁻¹ * (star (linkSource E 𝔰 p) ⬝ᵥ S.positiveMiddleGram *ᵥ linkSource E 𝔰 q +
        star (linkTarget E 𝔰 p) ⬝ᵥ S.positiveMiddleGram *ᵥ linkTarget E 𝔰 q) := by
  have h_split : star p ⬝ᵥ fromBlocks S.positiveMiddleGram 0 0 S.positiveMiddleGram *ᵥ q =
      star (p ∘ inl) ⬝ᵥ S.positiveMiddleGram *ᵥ (q ∘ inl) +
        star (p ∘ inr) ⬝ᵥ S.positiveMiddleGram *ᵥ (q ∘ inr) := by
    simp [fromBlocks_mulVec, dotProduct]
  rw [positivePairGram_eq_smul_fromBlocks, smul_mulVec, dotProduct_smul, h_split]
  simp [dotProduct_positiveMiddleGram_mulVec_eq_sum_add, linkSource, linkTarget]
  ring

/-- For pairs `p`, `q` in the link of `γ`, the form `positivePairGram` is the product of their images
under `linkSource` for the Gram matrix `S.positiveMiddleGram = diag(1, N)` on the middle coordinates.
The name `linkMetric_form_of_mem_link` described this comparison on the link. -/
theorem positivePairGram_form_of_mem_link {p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (hq : q ∈ link γ) :
    star p ⬝ᵥ S.positivePairGram *ᵥ q =
      star (linkSource E 𝔰 p) ⬝ᵥ S.positiveMiddleGram *ᵥ linkSource E 𝔰 q := by
  rw [dotProduct_positivePairGram_mulVec, ← form_linkSource_eq_form_linkTarget hp hq]
  ring

/-- If the columns of `v` are independent (`v` has a left inverse), then their Gram matrix for
`S.positivePairGram` has nonzero determinant. -/
lemma det_gram_positivePairGram_ne_zero (h : HasLeftInv v) : (vᴴ * S.positivePairGram * v).det ≠ 0 := by
  -- At a complex embedding `Φ w` the form `S.positivePairGram` is positive definite and `v` stays
  -- injective.
  obtain ⟨l, hl⟩ := h
  let w : NumberField.InfinitePlace E := Classical.ofNonempty
  have h_inj : (v.map (Φ w)).mulVec.Injective :=
    HasLeftInv.injective_mulVec ⟨l.map (Φ w), by simp [← Matrix.map_mul, hl]⟩
  apply_fun Φ w
  simpa [map_det, map_conjTranspose] using
    ((positivePairGram_posDef w).conjTranspose_mul_mul_same h_inj).det_pos.ne'

omit [CMType E] in
/-- If `v` has a left inverse, the number of its columns is the dimension of their span. -/
lemma card_eq_finrank_colSpan {v : Matrix σ τ E} (h : HasLeftInv v) :
    Fintype.card τ = Module.finrank E (colSpan v) := by
  classical
  simp [v.mulVecLin.finrank_range_of_inj h.injective_mulVec]

/-- In the lattice coordinates `S.classCoord c`, the frame pair `framePair γ` (entries embedded in
the finite adeles) is `framePair` of `S.translateByClassReps c c' γ`, namely h_c⁻¹ γ h_c'. -/
lemma classCoord_mul_framePair :
    S.classCoord c * finAdeleMatrix (framePair γ) = framePair (S.translateByClassReps c c' γ) := by
  rw [framePair, framePair, frameImage_translateByClassReps]
  simp [← ext_iff, classCoord_eq_fromBlocks, Fin.forall_fin_succ', Matrix.mul_apply,
    Matrix.one_apply]

/-- In the lattice coordinates `S.classCoord c`, the pair `isotropicFramePair γ` = (A | γ A) of
isotropic frames (entries embedded in the finite adeles) is `isotropicFramePair` of
`S.translateByClassReps c c' γ`, namely h_c⁻¹ γ h_c'. -/
lemma classCoord_mul_isotropicFramePair :
    S.classCoord c * finAdeleMatrix (isotropicFramePair γ) =
      isotropicFramePair (S.translateByClassReps c c' γ) :=
  -- both sides are the columns of index `castSucc a` of `classCoord_mul_framePair`
  congrArg (submatrix · id (Sum.map Fin.castSucc Fin.castSucc)) classCoord_mul_framePair

/-- Let `k = S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'` be the matrix of the rational element `γ`
in the bases of the lattices of the classes `c` and `c'`, and let `C = S.classCoord c` take rational
coordinates to those of the lattice of `c`. In these the form has the Gram matrix
`J = (S.latticeMiddle (𝔸f E)).splitGram`, made of `ϱ` hyperbolic pairs around the middle block
`S.latticeMiddle`; in rational coordinates it has the Gram matrix `J₀ = S.ratGram`. Write `F_g(k)`
for the columns with the indices `g` of `framePair k = (f | k f)`. Then
`F_g(k)ᴴ J (C t) = F_g(γ)ᴴ J₀ t` as finite adelic matrices, for every rational matrix `t` with rows
indexed by the basis `e₁, …, e_ϱ, x_i, z, e*₁, …, e*_ϱ`. -/
lemma framePair_translateByClassReps_mul_classCoord {S : BesselSeriesData E 𝔰} {ι ρ : Type}
    (c c' : S.Classes) (γ : S.G E) (g : ι → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1))
    (t : Matrix 𝔰.BesselIndex ρ E) :
    ((framePair (S.translateByClassReps c c' γ)).submatrix id g)ᴴ *
      (S.latticeMiddle (𝔸f E)).splitGram *
        (S.classCoord c * finAdeleMatrix t) =
      finAdeleMatrix (((framePair γ).submatrix id g)ᴴ * S.ratGram * t) := by
  classical
  -- selecting columns commutes with the change of coordinates
  have h_select : (framePair (S.translateByClassReps c c' γ)).submatrix id g =
      S.classCoord c * finAdeleMatrix ((framePair γ).submatrix id g) :=
    congrArg (submatrix · id g) classCoord_mul_framePair.symm
  rw [h_select, classCoord_gram]

/-- If the matrix of `k` has entries in a subring `O`, so has the pair `(f | k f)` of frames. -/
lemma isIntMatrix_framePair {O : Subring R} (hk : IsIntMatrix O k.val.val) :
    IsIntMatrix O (framePair k) := by
  simp [IsIntMatrix, ite_mem, hk _, Matrix.one_apply]

end PoincareMap.BesselSeriesData

end LinkLifts

end
