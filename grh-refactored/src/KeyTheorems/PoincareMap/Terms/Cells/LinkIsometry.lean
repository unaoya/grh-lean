module

public import KeyTheorems.PoincareMap.Terms.Cells.StableCells
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Source and target of a link

The link gives a pair of points in the middle space. Swapping their last coordinates
gives the source and target in the positive form on `X₀ ⊥ E z⁺`.

## Main definitions and results

* `linkSourceEquiv` and `linkTargetEquiv` identify the link with the two spaces.
* `linkIsometry` takes a source point to its corresponding target point and preserves
  `positiveMiddleGram`.
* `linkSourceOnCommonPerp` maps the common orthogonal complement onto the source.

## Relation to the literature

Source: new. Part of the description of the terms of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

section LinkIsometry

open Matrix Module Fin Sum Function

namespace PoincareMap

/-- Over a field with involution a matrix and its conjugate transpose have the same rank. -/
lemma rank_conjTranspose_eq {F m n : Type} [Field F] [StarRing F] [Fintype m] [Fintype n]
    (A : Matrix m n F) : Aᴴ.rank = A.rank := by
  -- `Aᴴ` is the transpose of `A.map star`, and `star` is a semilinear bijection that carries the
  -- span of the columns of `A` onto the span of those of `A.map star`, so keeps its dimension.
  let e : (m → F) ≃ₗ⋆[F] (m → F) := starLinearEquiv F
  let W : Submodule F (m → F) := Submodule.span F (Set.range A.col)
  have h_span : Submodule.span F (Set.range (A.map star).col) = W.map e.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have h_rank : Module.rank F W = Module.rank F (W.map e.toLinearMap) :=
    rank_eq_of_equiv_equiv star (e.submoduleMap W).toAddEquiv star_involutive.bijective
      (e.submoduleMap W).map_smulₛₗ
  calc Aᴴ.rank = (A.map star).rank := rank_transpose (A.map star)
    _ = finrank F (W.map e.toLinearMap) := by rw [rank_eq_finrank_span_cols, h_span]
    _ = finrank F W := (congrArg Cardinal.toNat h_rank).symm
    _ = A.rank := (rank_eq_finrank_span_cols A).symm

/-- The columns of two matrices set side by side span the sum of the two column spaces. -/
lemma colSpan_fromCols {K m n₁ n₂ : Type*} [CommRing K] [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ K) (B : Matrix m n₂ K) : colSpan (A.fromCols B) = colSpan A ⊔ colSpan B := by
  ext v
  simp only [Submodule.mem_sup, LinearMap.mem_range, mulVecLin_apply, exists_exists_eq_and]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ inl, c ∘ inr, by rw [← hc, fromCols_mulVec]⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨a ⊕ᵥ b, (fromCols_mulVec_sumElim A B a b).trans hab⟩⟩

namespace BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- The space `M A` spanned by the columns `M e_1, …, M e_ϱ`, where `A = ⟨e_1, …, e_ϱ⟩`.
The name `isotropicSpan` referred to moving the standard isotropic space by `M`. -/
def mapStandardIsotropicSpan (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) : Submodule E (𝔰.BesselIndex → E) :=
  colSpan ((frameImage M).submatrix id castSucc)

/-- The space `I_γ = A ∩ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. -/
def commonIsotropic (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  mapStandardIsotropicSpan 1 ⊓ mapStandardIsotropicSpan γ.val.val

/-- The orthogonal complement `(A + γ A)^⊥`, where `A = ⟨e_1, …, e_ϱ⟩`, for the form
`S.ratGram = (S.ratMiddle E).splitGram` of `ϱ` hyperbolic planes and the space `X₀ ⊥ E z_N`. -/
def isotropicPerp (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  ((isotropicFramePair γ)ᴴ * S.ratGram).mulVecLin.ker

variable (S) in
/-- The Gram matrix of the positive space `X₀ ⊥ E z⁺`, where `X₀` has an orthonormal basis and `z⁺`
has the norm `S.N`, the prime of the filling `S`.
The name `positiveGram` referred to the positive definite form on these middle coordinates. -/
def positiveMiddleGram : 𝔰.Form E := diagonal (1 ⊕ᵥ fun _ : Unit ↦ S.N)

variable (E 𝔰) in
/-- The map that sends the pair of classes `(y₀ + λ' z_N, y₀' + λ z_N)` to `y₀ + λ z⁺`. -/
def linkSource : (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) →ₗ[E] (𝔰.MiddleIndex → E) :=
  .funLeft E E (Sum.elim (inl ∘ inl) (inr ∘ inr))

variable (E 𝔰) in
/-- The map that sends the pair of classes `(y₀ + λ' z_N, y₀' + λ z_N)` to `y₀' + λ' z⁺`. -/
def linkTarget : (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) →ₗ[E] (𝔰.MiddleIndex → E) :=
  .funLeft E E (Sum.elim (inr ∘ inl) (inl ∘ inr))

omit [CMType E] in
/-- A pair `p` of classes (a function on `𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex`) is determined by its two
images `linkSource E 𝔰 p` and `linkTarget E 𝔰 p` in `X₀ ⊥ E z⁺`. -/
lemma eq_of_linkSource_eq_of_linkTarget_eq {p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (h_source : linkSource E 𝔰 p = linkSource E 𝔰 q)
    (h_target : linkTarget E 𝔰 p = linkTarget E 𝔰 q) : p = q := by
  ext ((j | z) | (j | z))
  exacts [congrFun h_source (inl j), congrFun h_target (inr z), congrFun h_target (inl j),
    congrFun h_source (inr z)]

/-- The form `S.positiveMiddleGram` of `X₀ ⊥ E z⁺` in coordinates: `𝔰.κ` indexes an orthonormal basis of
`X₀`, and `z⁺`, at the index `inr ()`, has the norm `S.N`. -/
lemma dotProduct_positiveMiddleGram_mulVec_eq_sum_add (a b : 𝔰.MiddleIndex → E) :
    star a ⬝ᵥ S.positiveMiddleGram *ᵥ b =
      ∑ j : 𝔰.κ, star (a (inl j)) * b (inl j) + S.N * (star (a (inr ())) * b (inr ())) := by
  simp [positiveMiddleGram, dotProduct, mulVec_diagonal, mul_left_comm]

/-- The form `S.ratMiddle E` of `X₀ ⊥ E z_N` in coordinates: `𝔰.κ` indexes an orthonormal basis of
`X₀`, and `z_N`, at the index `inr ()`, has the norm `-S.N`. -/
lemma dotProduct_ratMiddle_mulVec_eq_sum_sub (a b : 𝔰.MiddleIndex → E) :
    star a ⬝ᵥ S.ratMiddle E *ᵥ b =
      ∑ j : 𝔰.κ, star (a (inl j)) * b (inl j) - S.N * (star (a (inr ())) * b (inr ())) := by
  simp [Shape.middleGram, dotProduct, mulVec, mul_left_comm, sub_eq_add_neg,
    Matrix.one_apply]

/-- The form of the space `X₀ ⊥ E z⁺` is anisotropic: only the zero vector has norm `0`. -/
lemma eq_zero_of_positiveMiddleGram_form_eq_zero {a : 𝔰.MiddleIndex → E}
    (h_norm : star a ⬝ᵥ S.positiveMiddleGram *ᵥ a = 0) : a = 0 := by
  let v : NumberField.InfinitePlace E := Classical.ofNonempty
  -- At an infinite place the norm is a sum of squares with positive weights.
  have h_sum : ∑ j : 𝔰.κ, ‖Φ v (a (inl j))‖ ^ 2 + S.N * ‖Φ v (a (inr ()))‖ ^ 2 = 0 := by
    simpa [dotProduct_positiveMiddleGram_mulVec_eq_sum_add, ← Complex.ofReal_inj, Complex.conj_mul'] using
      congrArg (Φ v) h_norm
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h_sum
  simpa [funext_iff, Unique.forall_iff, S.N_prime.ne_zero] using h_sum

/-! ### The rank of the link and the link isometry -/

/-- A vector `y` is orthogonal to `A` and `γ A`, where `A` is the span of `e_1, …, e_ϱ`, if and only
if the coordinates of `y` and of `γ⁻¹ y` at the dual basis vectors `e*_a` vanish. -/
lemma mem_isotropicPerp {γ : S.G E} {y : 𝔰.BesselIndex → E} : y ∈ isotropicPerp γ ↔
    (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧ ∀ a : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ y) (eStar a) = 0 :=
  orthogonal_isotropicFramePair_iff

/-- The link of `γ` is the image of `(A + γ A)^⊥` under the map `linkMatrix γ`, which sends `y` to
the pair of the middle coordinates of `y` and of `γ⁻¹ y`. -/
lemma link_eq_map (γ : S.G E) : link γ = (isotropicPerp γ).map (linkMatrix γ).mulVecLin := rfl

/-- A pair lies in the link of `γ` if and only if it consists of the middle coordinates of `y` and
of `γ⁻¹ y` for some `y` in `(A + γ A)^⊥`. -/
lemma mem_link_iff_exists_mem_isotropicPerp {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ link γ ↔ ∃ y ∈ isotropicPerp γ, linkMatrix γ *ᵥ y = p := Submodule.mem_map

/-- The classes in `X₀ ⊥ E z_N` of `y` and `γ⁻¹ y`, for `y` orthogonal to `A` and `γ A`, form a
pair in the link of `γ`. -/
lemma linkMatrix_mulVec_mem_link {γ : S.G E} {y : 𝔰.BesselIndex → E} (hy : y ∈ isotropicPerp γ) :
    linkMatrix γ *ᵥ y ∈ link γ := ⟨y, hy, rfl⟩

/-- The map `linkSource` sends the pair `linkMatrix γ *ᵥ y` of middle blocks of `y` and `γ⁻¹ y` to
`y₀ + λ z⁺`, where `y₀` are the coordinates of `y` in `X₀` (indices `𝔰.indexX₀`) and `λ` is the
coordinate of `γ⁻¹ y` at `z_N` (index `𝔰.z`). -/
lemma linkSource_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkSource E 𝔰 (linkMatrix γ *ᵥ y) =
      (y ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ (γ⁻¹.val.val *ᵥ y) 𝔰.z := by
  rw [linkMatrix_mulVec]
  ext (i | i) <;> rfl

/-- The map `linkTarget` sends the pair `linkMatrix γ *ᵥ y` of middle blocks of `y` and `γ⁻¹ y` to
`y₀' + λ' z⁺`, where `y₀'` are the coordinates of `γ⁻¹ y` in `X₀` (indices `𝔰.indexX₀`) and `λ'`
is the coordinate of `y` at `z_N` (index `𝔰.z`). -/
lemma linkTarget_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkTarget E 𝔰 (linkMatrix γ *ᵥ y) =
      ((γ⁻¹.val.val *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ y 𝔰.z := by
  rw [linkMatrix_mulVec]
  ext (i | i) <;> rfl

/-- If `y` and `y'` lie in `A^⊥`, that is, their coordinates at the `e*_a` vanish, then their
product for the form `S.ratGram` of the whole space is the product of their middle coordinates for
the form `S.ratMiddle E` of `A^⊥ / A = X₀ ⊥ E z_N`. -/
lemma ratGram_form_of_eStar_eq_zero {y y' : 𝔰.BesselIndex → E}
    (hy : ∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) (hy' : ∀ a : Fin 𝔰.ϱ, y' (eStar a) = 0) :
    star y ⬝ᵥ S.ratGram *ᵥ y' =
      star (fun b : 𝔰.MiddleIndex ↦ y (inr (inl b))) ⬝ᵥ
        S.ratMiddle E *ᵥ fun b : 𝔰.MiddleIndex ↦ y' (inr (inl b)) := by
  simp [splitGram_mulVec, dotProduct, hy, hy']

/-- For pairs `p`, `q` in the link of `γ`, the product in the positive space `X₀ ⊥ E z⁺` of their
images under `linkSource` equals that of their images under `linkTarget`. -/
lemma form_linkSource_eq_form_linkTarget {γ : S.G E} {p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (hq : q ∈ link γ) :
    star (linkSource E 𝔰 p) ⬝ᵥ S.positiveMiddleGram *ᵥ linkSource E 𝔰 q =
      star (linkTarget E 𝔰 p) ⬝ᵥ S.positiveMiddleGram *ᵥ linkTarget E 𝔰 q := by
  obtain ⟨y, hy_perp, rfl⟩ : ∃ y ∈ isotropicPerp γ, linkMatrix γ *ᵥ y = p :=
    mem_link_iff_exists_mem_isotropicPerp.1 hp
  obtain ⟨hy, hγy⟩ : (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧
      ∀ a : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ y) (eStar a) = 0 := mem_isotropicPerp.1 hy_perp
  -- Likewise `q` comes from some `y'`.
  obtain ⟨y', hy'_perp, rfl⟩ := mem_link_iff_exists_mem_isotropicPerp.1 hq
  obtain ⟨hy', hγy'⟩ := mem_isotropicPerp.1 hy'_perp
  -- Compare the product of `y`, `y'` with that of `γ⁻¹ y`, `γ⁻¹ y'`, and move the terms in `z_N`.
  have h_unitary : star (γ⁻¹.val.val *ᵥ y) ⬝ᵥ S.ratGram *ᵥ γ⁻¹.val.val *ᵥ y' =
      star y ⬝ᵥ S.ratGram *ᵥ y' := U.form_mulVec_mulVec γ⁻¹ y y'
  rw [ratGram_form_of_eStar_eq_zero hγy hγy', ratGram_form_of_eStar_eq_zero hy hy',
    dotProduct_ratMiddle_mulVec_eq_sum_sub, dotProduct_ratMiddle_mulVec_eq_sum_sub] at h_unitary
  simp only [dotProduct_positiveMiddleGram_mulVec_eq_sum_add, linkMatrix_mulVec, linkSource, linkTarget,
    LinearMap.funLeft_apply, elim_inl, elim_inr, Function.comp_apply]
  linear_combination -h_unitary

/-- A pair `p = (y₀ + λ' z_N, y₀' + λ z_N)` in the link vanishes as soon as one of its images
`linkSource p = y₀ + λ z⁺` and `linkTarget p = y₀' + λ' z⁺` in the positive space `X₀ ⊥ E z⁺`
vanishes. -/
lemma eq_zero_of_linkSource_or_linkTarget_eq_zero {γ : S.G E}
    {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (h_zero : linkSource E 𝔰 p = 0 ∨ linkTarget E 𝔰 p = 0) : p = 0 := by
  -- The two images have the same norm in a positive space, so they vanish together.
  have h_norm := form_linkSource_eq_form_linkTarget hp hp
  obtain ⟨h_source, h_target⟩ : linkSource E 𝔰 p = 0 ∧ linkTarget E 𝔰 p = 0 := by
    obtain h | h := h_zero
    · exact ⟨h, eq_zero_of_positiveMiddleGram_form_eq_zero (S := S) (by simp [← h_norm, h])⟩
    · exact ⟨eq_zero_of_positiveMiddleGram_form_eq_zero (S := S) (by simp [h_norm, h]), h⟩
  exact eq_of_linkSource_eq_of_linkTarget_eq (by simp [h_source]) (by simp [h_target])

omit [CMType E] in
/-- A vector lies in the span `A` of `e_1, …, e_ϱ` if and only if its coordinates outside the first
block vanish. -/
lemma mem_mapStandardIsotropicSpan_one {y : 𝔰.BesselIndex → E} :
    y ∈ mapStandardIsotropicSpan (𝔰 := 𝔰) 1 ↔ ∀ i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ, y (inr i) = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ i
    simp [mulVec, dotProduct]
  · intro hy
    refine ⟨fun a ↦ y (inl a), funext fun i ↦ ?_⟩
    rcases i with a | i <;> simp [mulVec, dotProduct, Matrix.one_apply, hy]

omit [CMType E] in
/-- The span of `M e_1, …, M e_ϱ` is the image under `M` of the span `A` of `e_1, …, e_ϱ`. -/
lemma mapStandardIsotropicSpan_eq_map (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :
    mapStandardIsotropicSpan M = (mapStandardIsotropicSpan 1).map M.mulVecLin := by
  rw [mapStandardIsotropicSpan, mapStandardIsotropicSpan, colSpan, colSpan, ← LinearMap.range_comp, ← mulVecLin_mul]
  congr 2
  ext i a
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- A vector `y` lies in `γ A` if and only if `γ⁻¹ y` lies in `A`, the span of `e_1, …, e_ϱ`. -/
lemma mem_mapStandardIsotropicSpan_coe {γ : S.G E} {y : 𝔰.BesselIndex → E} :
    y ∈ mapStandardIsotropicSpan γ ↔ γ⁻¹.val.val *ᵥ y ∈ mapStandardIsotropicSpan 1 := by
  rw [mapStandardIsotropicSpan_eq_map, Submodule.mem_map]
  refine ⟨?_, fun hy ↦ ⟨γ⁻¹.val.val *ᵥ y, hy, by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

/-- A vector `y` lies in `commonIsotropic γ` if and only if it lies in `isotropicPerp γ` and
`linkMatrix γ *ᵥ y = 0`. -/
lemma mem_commonIsotropic {γ : S.G E} {y : 𝔰.BesselIndex → E} :
    y ∈ commonIsotropic γ ↔ y ∈ isotropicPerp γ ∧ linkMatrix γ *ᵥ y = 0 := by
  rw [commonIsotropic, Submodule.mem_inf, mem_mapStandardIsotropicSpan_coe, mem_mapStandardIsotropicSpan_one,
    mem_mapStandardIsotropicSpan_one, mem_isotropicPerp, linkMatrix_mulVec]
  -- Both sides say that the middle and the last block of `y` and of `γ⁻¹ y` vanish.
  simp only [funext_iff, Sum.forall (α := 𝔰.MiddleIndex), elim_inl, elim_inr, Pi.zero_apply]
  rw [and_and_and_comm, and_comm]

/-- The space `γ A`, spanned by `γ e_1, …, γ e_ϱ`, has rank `ϱ`. -/
lemma finrank_mapStandardIsotropicSpan_coe (γ : S.G E) : finrank E (mapStandardIsotropicSpan γ.val.val) = 𝔰.ϱ := by
  -- The first `ϱ` rows of `γ⁻¹` are a left inverse of the first `ϱ` columns of `γ`.
  have h_inj : Injective ((frameImage γ.val.val).submatrix id castSucc).mulVecLin :=
    HasLeftInv.injective_mulVec ⟨γ⁻¹.val.val.submatrix inl id, Matrix.ext fun a b ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ γ.val.inv_mul (inl a) (inl b)⟩
  rw [mapStandardIsotropicSpan, LinearMap.finrank_range_of_inj h_inj, finrank_fin_fun]
/-- The columns `e_1, …, e_ϱ, γ e_1, …, γ e_ϱ` of `isotropicFramePair γ` span `A + γ A`, where `A`
is the span of `e_1, …, e_ϱ`. -/
lemma colSpan_isotropicFramePair (γ : S.G E) :
    colSpan (isotropicFramePair γ) = mapStandardIsotropicSpan 1 ⊔ mapStandardIsotropicSpan γ.val.val := by
  rw [mapStandardIsotropicSpan, mapStandardIsotropicSpan, ← colSpan_fromCols]
  congr 1
  ext i (a | a) <;> rfl

/-- Let `A` be the span of `e_1, …, e_ϱ`. The rank of `A + γ A`, the column space of
`isotropicFramePair γ`, and the rank of `commonIsotropic γ = A ∩ γ A` add up to `2 ϱ`. -/
lemma rank_isotropicFramePair_add_finrank_commonIsotropic (γ : S.G E) :
    (isotropicFramePair γ).rank + finrank E (commonIsotropic γ) = 2 * 𝔰.ϱ := by
  have h_one : finrank E (mapStandardIsotropicSpan (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)) = 𝔰.ϱ :=
    finrank_mapStandardIsotropicSpan_coe (1 : S.G E)
  rw [rank, ← colSpan, colSpan_isotropicFramePair, commonIsotropic,
    Submodule.finrank_sup_add_finrank_inf_eq, h_one, finrank_mapStandardIsotropicSpan_coe, two_mul]

/-- Let `A = ⟨e_1, …, e_ϱ⟩`. The rank of `A + γ A`, which is the column space of
`isotropicFramePair γ`, plus the rank of its orthogonal complement `isotropicPerp γ` equals the rank
`𝔰.r` of the whole space. -/
lemma rank_add_finrank_isotropicPerp (γ : S.G E) :
    (isotropicFramePair γ).rank + finrank E (isotropicPerp γ) = 𝔰.r := by
  have h_unit : IsUnit S.ratGram.det := (isUnit_iff_isUnit_det _).1 Floors.IsHermitianUnit.isUnit
  have h_rank : ((isotropicFramePair γ)ᴴ * S.ratGram).rank = (isotropicFramePair γ).rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ h_unit, rank_conjTranspose_eq]
  rw [← h_rank, Shape.r, ← finrank_fintype_fun_eq_card E]
  exact ((isotropicFramePair γ)ᴴ * S.ratGram).mulVecLin.finrank_range_add_finrank_ker

/-- The rank of `link γ` plus the rank of `commonIsotropic γ` (the space `I_γ = A ∩ γ A`, with
`A = ⟨e_1, …, e_ϱ⟩`) equals the rank of `isotropicPerp γ = (A + γ A)^⊥`. So the link has the rank of
`(A + γ A)^⊥ / I_γ`. -/
lemma finrank_link_add_finrank_commonIsotropic (γ : S.G E) :
    finrank E (link γ) + finrank E (commonIsotropic γ) = finrank E (isotropicPerp γ) := by
  have h_ker : commonIsotropic γ = isotropicPerp γ ⊓ (linkMatrix γ).mulVecLin.ker :=
    Submodule.ext fun _ ↦ mem_commonIsotropic
  -- This is the rank-nullity formula for `linkMatrix γ` restricted to `(A + γ A)^⊥`.
  rw [← ((linkMatrix γ).mulVecLin.domRestrict (isotropicPerp γ)).finrank_range_add_finrank_ker,
    LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, ← h_ker, link_eq_map]

/-- The link `link γ` consists of the pairs of middle blocks of `y` and `γ⁻¹ y`, for `y` orthogonal
to `A = ⟨e_1, …, e_ϱ⟩` and to `γ A`. It has rank `𝔰.k + 1`, where `𝔰.k` is the rank of `X₀`. -/
lemma finrank_link (γ : S.G E) : finrank E (link γ) = 𝔰.k + 1 := by
  -- The rank is that of `(A + γ A)^⊥ / I_γ`, which is `r - 2 ϱ`.
  have h_quot : finrank E (link γ) + finrank E (commonIsotropic γ) = finrank E (isotropicPerp γ) :=
    finrank_link_add_finrank_commonIsotropic γ
  have h_sum : (isotropicFramePair γ).rank + finrank E (commonIsotropic γ) = 2 * 𝔰.ϱ :=
    rank_isotropicFramePair_add_finrank_commonIsotropic γ
  have h_perp : (isotropicFramePair γ).rank + finrank E (isotropicPerp γ) = 𝔰.r :=
    rank_add_finrank_isotropicPerp γ
  have h_r : 𝔰.r = 𝔰.ϱ + (𝔰.k + 1 + 𝔰.ϱ) := by simp [Shape.r]
  lia

/-- A linear map from pairs of middle coordinate vectors to middle coordinate vectors that is
injective on the link of `γ` is a bijection from the link onto the middle coordinate vectors. -/
lemma bijective_domRestrict_link {γ : S.G E}
    {f : (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) →ₗ[E] (𝔰.MiddleIndex → E)}
    (h_inj : ∀ p ∈ link γ, f p = 0 → p = 0) : Bijective (f.domRestrict (link γ)) := by
  have h_injective : Injective (f.domRestrict (link γ)) :=
    (injective_iff_map_eq_zero _).2 fun ⟨p, hp⟩ h ↦ Subtype.ext (h_inj p hp h)
  exact ⟨h_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_link])).1 h_injective⟩

/-- The bijection `(y₀ + λ' z_N, y₀' + λ z_N) ↦ y₀ + λ z⁺` from the link onto `X₀ ⊥ E z⁺`. -/
def linkSourceEquiv (γ : S.G E) : link γ ≃ₗ[E] (𝔰.MiddleIndex → E) :=
  .ofBijective ((linkSource E 𝔰).domRestrict (link γ))
    (bijective_domRestrict_link fun _ hp h ↦
      eq_zero_of_linkSource_or_linkTarget_eq_zero hp (.inl h))

/-- The bijection `(y₀ + λ' z_N, y₀' + λ z_N) ↦ y₀' + λ' z⁺` from the link onto `X₀ ⊥ E z⁺`. -/
def linkTargetEquiv (γ : S.G E) : link γ ≃ₗ[E] (𝔰.MiddleIndex → E) :=
  .ofBijective ((linkTarget E 𝔰).domRestrict (link γ))
    (bijective_domRestrict_link fun _ hp h ↦
      eq_zero_of_linkSource_or_linkTarget_eq_zero hp (.inr h))

lemma linkSourceEquiv_apply (γ : S.G E) (p : link γ) : linkSourceEquiv γ p = linkSource E 𝔰 p :=
  rfl

lemma linkTargetEquiv_apply (γ : S.G E) (p : link γ) : linkTargetEquiv γ p = linkTarget E 𝔰 p :=
  rfl

/-- The link isometry `Υ_γ` of `X₀ ⊥ E z⁺`: for a pair `(y₀ + λ' z_N, y₀' + λ z_N)` in the link of
`γ`, it sends `y₀ + λ z⁺` to `y₀' + λ' z⁺`. Here `z_N` has the norm `-N` and `z⁺` the norm `N`,
for the prime `N = S.N` of the filling `S`. -/
def linkIsometry (γ : S.G E) : (𝔰.MiddleIndex → E) ≃ₗ[E] (𝔰.MiddleIndex → E) :=
  (linkSourceEquiv γ).symm ≪≫ₗ linkTargetEquiv γ

/-- For `p = (y₀ + λ' z_N, y₀' + λ z_N)` in the link of `γ`, the isometry `Υ_γ` sends
`linkSource p = y₀ + λ z⁺` to `linkTarget p = y₀' + λ' z⁺`. -/
lemma linkIsometry_linkSource {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) : linkIsometry γ (linkSource E 𝔰 p) = linkTarget E 𝔰 p := by
  rw [← linkSourceEquiv_apply γ ⟨p, hp⟩, ← linkTargetEquiv_apply γ ⟨p, hp⟩, linkIsometry,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- The pair in the link of `γ` with source `a`. -/
def linkPairOfSource (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E :=
  (linkSourceEquiv γ).symm a

/-- The pair belongs to the link and has the prescribed source. -/
lemma linkPairOfSource_spec (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    linkPairOfSource γ a ∈ link γ ∧ linkSource E 𝔰 (linkPairOfSource γ a) = a :=
  ⟨((linkSourceEquiv γ).symm a).property,
    (linkSourceEquiv_apply γ ((linkSourceEquiv γ).symm a)).symm.trans
      ((linkSourceEquiv γ).apply_symm_apply a)⟩

/-- The columns of the link with the standard coordinate vectors as sources.
The name `linkBasisMatrix` referred to writing the link in this basis. -/
def linkBasisMatrixOfStandardSource (γ : S.G E) : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) 𝔰.MiddleIndex E :=
  ((link γ).subtype ∘ₗ (linkSourceEquiv γ).symm.toLinearMap).toMatrix'

/-- The link basis spans the link, and the source projection is its left inverse. -/
lemma linkBasisMatrixOfStandardSource_spec (γ : S.G E) :
    (linkSource E 𝔰).toMatrix' * linkBasisMatrixOfStandardSource γ = 1 ∧ colSpan (linkBasisMatrixOfStandardSource γ) = link γ := by
  let f := (link γ).subtype ∘ₗ (linkSourceEquiv γ).symm.toLinearMap
  have hf : (linkBasisMatrixOfStandardSource γ).mulVecLin = f := by
    rw [linkBasisMatrixOfStandardSource, ← toLin'_apply', toLin'_toMatrix']
  have h_source : linkSource E 𝔰 ∘ₗ f = LinearMap.id :=
    LinearMap.ext fun a ↦ (linkPairOfSource_spec γ a).2
  have h_range : f.range = link γ := by simp [f]
  refine ⟨?_, by rw [colSpan, hf, h_range]⟩
  change (linkSource E 𝔰).toMatrix' * f.toMatrix' = 1
  rw [← LinearMap.toMatrix'_comp, h_source, LinearMap.toMatrix'_id]

/-- The map `Υ_γ = linkIsometry γ` preserves the form of the positive space `X₀ ⊥ E z⁺`, whose Gram
matrix is `S.positiveMiddleGram`. -/
theorem dotProduct_positiveMiddleGram_mulVec_linkIsometry (γ : S.G E) (a b : 𝔰.MiddleIndex → E) :
    star (linkIsometry γ a) ⬝ᵥ S.positiveMiddleGram *ᵥ linkIsometry γ b =
      star a ⬝ᵥ S.positiveMiddleGram *ᵥ b := by
  obtain ⟨hp, ha⟩ := linkPairOfSource_spec γ a
  obtain ⟨hq, hb⟩ := linkPairOfSource_spec γ b
  simpa only [← linkIsometry_linkSource hp, ← linkIsometry_linkSource hq, ha, hb] using
    (form_linkSource_eq_form_linkTarget hp hq).symm

/-- The map `y ↦ y₀ + λ z⁺` on `(A + γ A)^⊥`, where `y₀` is the `X₀`-part of `y` and `λ` is the
`z_N`-coordinate of `γ⁻¹ y`.
The name `perpToPositive` referred to the projection onto the positive source coordinates. -/
def linkSourceOnCommonPerp (γ : S.G E) : isotropicPerp γ →ₗ[E] (𝔰.MiddleIndex → E) :=
  (linkSource E 𝔰 ∘ₗ (linkMatrix γ).mulVecLin).domRestrict (isotropicPerp γ)

lemma linkSourceOnCommonPerp_apply (γ : S.G E) (y : isotropicPerp γ) :
    linkSourceOnCommonPerp γ y = linkSource E 𝔰 (linkMatrix γ *ᵥ y) :=
  rfl

/-- Let `A` be the span of `e_1, …, e_ϱ`. The space `commonIsotropic γ = A ∩ γ A` lies in
`isotropicPerp γ = (A + γ A)^⊥`. -/
lemma commonIsotropic_le_isotropicPerp (γ : S.G E) : commonIsotropic γ ≤ isotropicPerp γ :=
  fun _ hy ↦ (mem_commonIsotropic.1 hy).1

/-- Let `A` be the span of `e_1, …, e_ϱ`, and let `γ` lie in the unitary group `S.G E`. The map
`linkSourceOnCommonPerp γ` sends `y` in `isotropicPerp γ = (A + γ A)^⊥` to `y₀ + λ z⁺` in the positive space
`X₀ ⊥ E z⁺`. Here `z⁺` is a vector of norm `S.N`, `y₀` is the `X₀`-part of `y`, and `λ` is the
`z_N`-coordinate of `γ⁻¹ y`. The kernel of `linkSourceOnCommonPerp γ` is `commonIsotropic γ = A ∩ γ A`,
viewed inside `isotropicPerp γ`. -/
lemma ker_linkSourceOnCommonPerp (γ : S.G E) :
    (linkSourceOnCommonPerp γ).ker = (commonIsotropic γ).submoduleOf (isotropicPerp γ) := by
  ext ⟨y, hy⟩
  -- A pair in the link vanishes exactly when its image under `linkSource` vanishes.
  have h_zero : linkSource E 𝔰 (linkMatrix γ *ᵥ y) = 0 ↔ linkMatrix γ *ᵥ y = 0 :=
    ⟨fun h ↦ eq_zero_of_linkSource_or_linkTarget_eq_zero (linkMatrix_mulVec_mem_link hy) (.inl h),
      fun h ↦ by rw [h, map_zero]⟩
  calc (⟨y, hy⟩ : isotropicPerp γ) ∈ (linkSourceOnCommonPerp γ).ker
    _ ↔ linkMatrix γ *ᵥ y = 0 := by rw [LinearMap.mem_ker, linkSourceOnCommonPerp_apply, h_zero]
    _ ↔ y ∈ commonIsotropic γ := by rw [mem_commonIsotropic, and_iff_right hy]
    _ ↔ (⟨y, hy⟩ : isotropicPerp γ) ∈ (commonIsotropic γ).submoduleOf (isotropicPerp γ) := Iff.rfl

/-- The map `linkSourceOnCommonPerp γ`, `y ↦ y₀ + λ z⁺`, sends `isotropicPerp γ = (A + γ A)^⊥` onto
`X₀ ⊥ E z⁺`, where `A` is the span of `e_1, …, e_ϱ`. -/
lemma linkSourceOnCommonPerp_surjective (γ : S.G E) : Surjective (linkSourceOnCommonPerp γ) := by
  intro a
  obtain ⟨hp, ha⟩ := linkPairOfSource_spec γ a
  obtain ⟨y, hy, hy_link⟩ := mem_link_iff_exists_mem_isotropicPerp.1 hp
  exact ⟨⟨y, hy⟩, (linkSourceOnCommonPerp_apply γ ⟨y, hy⟩).trans
    ((congrArg (linkSource E 𝔰) hy_link).trans ha)⟩

/-- The space `commonIsotropic γ = A ∩ γ A`, for `A` the span of `e_1, …, e_ϱ`, lies in
`isotropicPerp γ = (A + γ A)^⊥`. The map `linkSourceOnCommonPerp γ`, `y ↦ y₀ + λ z⁺`, sends `y` to its
`X₀`-part `y₀` plus `λ z⁺`, where `λ` is the `z_N`-coordinate of `γ⁻¹ y`. It has kernel `A ∩ γ A`
and is surjective, so it induces a bijection from `(A + γ A)^⊥ / (A ∩ γ A)` onto `X₀ ⊥ E z⁺`. -/
theorem ker_linkSourceOnCommonPerp_and_surjective (γ : S.G E) :
    commonIsotropic γ ≤ isotropicPerp γ ∧
    (linkSourceOnCommonPerp γ).ker = (commonIsotropic γ).submoduleOf (isotropicPerp γ) ∧
    Surjective (linkSourceOnCommonPerp γ) :=
  ⟨commonIsotropic_le_isotropicPerp γ, ker_linkSourceOnCommonPerp γ, linkSourceOnCommonPerp_surjective γ⟩

/-- The link of `γ` is the graph of `Υ_γ`: a pair `p` lies in it if and only if `Υ_γ` sends
`linkSource p` to `linkTarget p`. -/
lemma mem_link_iff_linkIsometry {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ link γ ↔ linkIsometry γ (linkSource E 𝔰 p) = linkTarget E 𝔰 p := by
  refine ⟨linkIsometry_linkSource, fun h ↦ ?_⟩
  let q := linkPairOfSource γ (linkSource E 𝔰 p)
  obtain ⟨hq, h_source⟩ := linkPairOfSource_spec γ (linkSource E 𝔰 p)
  have h_target : linkTarget E 𝔰 q = linkTarget E 𝔰 p := by
    rw [← linkIsometry_linkSource hq, h_source, h]
  rwa [← eq_of_linkSource_eq_of_linkTarget_eq h_source h_target]

/-- Two elements of `S.G E` have the same link isometry if and only if they have the same link. -/
theorem linkIsometry_eq_iff {γ γ' : S.G E} :
    linkIsometry γ = linkIsometry γ' ↔ link γ = link γ' := by
  refine ⟨fun h ↦ Submodule.ext fun p ↦ ?_, fun h ↦ LinearEquiv.ext fun a ↦ ?_⟩
  · rw [mem_link_iff_linkIsometry, mem_link_iff_linkIsometry, h]
  · obtain ⟨hp, ha⟩ := linkPairOfSource_spec γ a
    exact (ha ▸ linkIsometry_linkSource hp).trans
      (ha ▸ linkIsometry_linkSource (h.le hp)).symm

/-- The product of two pairs `p`, `q` for the form `S.linkForm = T ⊕ -T`, where `T` is the form of
`X₀ ⊥ E z_N`, is the difference of the products, in the positive space `X₀ ⊥ E z⁺` with Gram matrix
`S.positiveMiddleGram`, of their images under `linkSource` and of their images under `linkTarget`. -/
lemma dotProduct_linkForm_mulVec_eq_sub (S : BesselSeriesData E 𝔰)
    (p q : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) :
    star p ⬝ᵥ S.linkForm *ᵥ q =
      star (linkSource E 𝔰 p) ⬝ᵥ S.positiveMiddleGram *ᵥ linkSource E 𝔰 q -
        star (linkTarget E 𝔰 p) ⬝ᵥ S.positiveMiddleGram *ᵥ linkTarget E 𝔰 q := by
  have h_split : star p ⬝ᵥ S.linkForm *ᵥ q = star (p ∘ inl) ⬝ᵥ S.ratMiddle E *ᵥ (q ∘ inl) -
      star (p ∘ inr) ⬝ᵥ S.ratMiddle E *ᵥ (q ∘ inr) := by
    simp [fromBlocks_mulVec, neg_mulVec, dotProduct, sub_eq_add_neg]
  simp only [h_split, dotProduct_ratMiddle_mulVec_eq_sum_sub,
    dotProduct_positiveMiddleGram_mulVec_eq_sum_add, linkSource, linkTarget,
    LinearMap.funLeft_apply, elim_inl, elim_inr, Function.comp_apply]
  ring

/-- The link of `γ` consists of the pairs of middle blocks of `y` and `γ⁻¹ y`, for `y` orthogonal to
`A = ⟨e_1, …, e_ϱ⟩` and to `γ A`. It is its own orthogonal complement for the form `S.linkForm` on
pairs of middle vectors, which is `S.ratMiddle E` on the first member minus `S.ratMiddle E` on the
second. -/
lemma _root_.PoincareMap.mem_link_iff_orthogonal {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ link γ ↔ ∀ q ∈ link γ, star q ⬝ᵥ S.linkForm *ᵥ p = 0 := by
  simp only [dotProduct_linkForm_mulVec_eq_sub, sub_eq_zero]
  refine ⟨fun hp q hq ↦ form_linkSource_eq_form_linkTarget hq hp, fun h_orth ↦ ?_⟩
  -- The difference `d` of `Υ_γ (linkSource p)` and `linkTarget p` is `linkTarget q` for some `q` in
  -- the link, and the hypothesis at `q` says that `d` has norm `0`.
  rw [mem_link_iff_linkIsometry, ← sub_eq_zero]
  set d : 𝔰.MiddleIndex → E := linkIsometry γ (linkSource E 𝔰 p) - linkTarget E 𝔰 p with hd
  let q := linkPairOfSource γ ((linkIsometry γ).symm d)
  obtain ⟨hq, h_source⟩ := linkPairOfSource_spec γ ((linkIsometry γ).symm d)
  have h_target : linkTarget E 𝔰 q = d := by
    rw [← linkIsometry_linkSource hq, h_source, LinearEquiv.apply_symm_apply]
  refine eq_zero_of_positiveMiddleGram_form_eq_zero (S := S) ?_
  calc star d ⬝ᵥ S.positiveMiddleGram *ᵥ d
      = star (linkTarget E 𝔰 q) ⬝ᵥ S.positiveMiddleGram *ᵥ linkIsometry γ (linkSource E 𝔰 p) -
          star (linkTarget E 𝔰 q) ⬝ᵥ S.positiveMiddleGram *ᵥ linkTarget E 𝔰 p := by
        rw [← dotProduct_sub, ← mulVec_sub, h_target]
    _ = 0 := by rw [← h_orth q hq, ← linkIsometry_linkSource hq,
      dotProduct_positiveMiddleGram_mulVec_linkIsometry, sub_self]

end BesselSeriesData

end PoincareMap

end LinkIsometry

end
