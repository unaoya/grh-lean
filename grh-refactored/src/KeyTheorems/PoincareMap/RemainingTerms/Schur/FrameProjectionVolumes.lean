module

public import KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic
public import KeyTheorems.PoincareMap.Terms.Cells.BorderedDeterminant
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Volumes of projected frames

Project the frame and its translate onto the negative subspace. The ratio of their volumes can
be computed with a negative basis.

## Relation to the literature

Source: new. Part of the Schur test for the remaining terms of the Poincaré map estimate, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap

open Fintype Matrix MeasureTheory Real ComplexOrder Norms.L2Operator RealPlace Fin
  IsHermitianInvolution

variable {𝔰 : Shape}

section Frame

variable (γ : 𝔰.G₁)

/-- The volume, up to a constant factor, of the projection of the frame to the negative space
`γ V₋`, where `V₋` is the `-1` eigenspace of `J₁`: the modulus of the determinant of the products
of the frame with the basis `γ (1 - J₁) frameCols` of `γ V₋`.
The former name `frameVolume` referred to this projected volume. -/
def negativeProjectionFrameVolume : ℝ :=
  ‖(((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * γ⁻¹.val.val * 𝔰.frameCols).det‖

/-- The coordinates in `X₀` of the vectors of the frame moved by `γ`, as columns. -/
def RealPlace.frameX₀Part : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) ℂ :=
  𝔰.definiteColsᴴ * γ.val.val * 𝔰.frameCols

/-- A vector `w` whose products with the columns of `(1 - J₁) * frameCols` vanish is fixed by `J₁`:
`J₁ w = w`. -/
lemma RealPlace.J₁_mulVec_eq_self {w : 𝔰.BesselIndex → ℂ}
    (hw : ((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ *ᵥ w = 0) : 𝔰.J₁ *ᵥ w = w := by
  ext a
  obtain a | (a | a) | a := a <;>
    simp_all [inclMatrix, dotProduct, mulVec, Matrix.mul_apply,
      funext_iff, forall_fin_succ', add_neg_eq_zero, J₁_eq, Matrix.one_apply]

/-- The hermitian form `J₁` on the combination `frameCols *ᵥ x` of the frame vectors equals
`-‖x top‖ ^ 2`, where `x top` is the coefficient of `z`. -/
lemma RealPlace.form_frameCols_mulVec (x : Fin (𝔰.ϱ + 1) → ℂ) :
    star (𝔰.frameCols *ᵥ x) ⬝ᵥ 𝔰.J₁ *ᵥ 𝔰.frameCols *ᵥ x = -(‖x 𝔰.top‖ ^ 2 : ℝ) := by
  simp [dotProduct, mulVec, Matrix.mul_apply, sum_univ_castSucc, J₁_eq,
    RCLike.conj_mul, Matrix.one_apply]

/-- The projection of the frame `e₁, …, e_ϱ, z` to `γ V₋` has positive volume
`negativeProjectionFrameVolume γ`. -/
lemma negativeProjectionFrameVolume_pos (γ : 𝔰.G₁) : 0 < negativeProjectionFrameVolume γ := by
  -- Let `v` be in the kernel and `w = γ⁻¹ (frameCols v)`. Then `w` is fixed by `J₁`, so its form
  -- is `|w| ^ 2`; the form is `≤ 0` on the span of the frame and `γ⁻¹` preserves it, so `w = 0`
  -- and `v = 0`.
  simp_rw [negativeProjectionFrameVolume, norm_pos_iff, ← exists_mulVec_eq_zero_iff.not, ← mulVec_mulVec]
  intro ⟨v, hv, h_ker⟩
  set w : 𝔰.BesselIndex → ℂ := γ⁻¹.val.val *ᵥ 𝔰.frameCols *ᵥ v
  have h_fix : 𝔰.J₁ *ᵥ w = w := J₁_mulVec_eq_self h_ker
  have h_form : star w ⬝ᵥ w = -(‖v 𝔰.top‖ ^ 2 : ℝ) := by
    calc
      _ = star w ⬝ᵥ 𝔰.J₁ *ᵥ w := by rw [h_fix]
      _ = star (𝔰.frameCols *ᵥ v) ⬝ᵥ 𝔰.J₁ *ᵥ 𝔰.frameCols *ᵥ v := U.form_mulVec_mulVec γ⁻¹ _ _
      _ = _ := form_frameCols_mulVec v
  have hw_zero : w = 0 :=
    dotProduct_star_self_pos_iff.not_left.1 (by simp [h_form, not_lt_of_ge])
  have hv_image : 𝔰.frameCols *ᵥ v = 0 := by simpa [w] using congrArg (γ.val.val *ᵥ ·) hw_zero
  -- Apply the left inverse `frameColsᴴ` of `frameCols`.
  simpa [inclMatrix_gram_eq_one besselFrame_injective, hv] using
    congrArg (𝔰.frameColsᴴ *ᵥ ·) hv_image

/-- The volume does not change when the point `y` is moved by a unipotent element `γ` that fixes
every vector of the frame. -/
lemma negativeProjectionFrameVolume_mul_left (hγ : γ ∈ besselU0) (y : 𝔰.G₁) :
    negativeProjectionFrameVolume (γ * y) = negativeProjectionFrameVolume y := by
  -- `γ⁻¹` fixes every frame vector, so it drops out of
  -- `(γ y)⁻¹ frameCols = y⁻¹ γ⁻¹ frameCols`.
  have h_fix : γ⁻¹.val.val * 𝔰.frameCols = 𝔰.frameCols := by
    have hf := frameVector_mul_of_mem_besselFixer (y := (1 : 𝔰.G₁))
      (mem_besselFixer_of_mem_besselU0 hγ)
    rw [mul_inclMatrix]
    ext a b
    simpa [frameVector, inclMatrix, Matrix.one_apply] using
      congrArg (fun f : Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex ↦ f b a) hf
  simp only [negativeProjectionFrameVolume, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc,
    h_fix]

@[fun_prop]
lemma continuous_negativeProjectionFrameVolume :
    Continuous (negativeProjectionFrameVolume : 𝔰.G₁ → ℝ) := by
  fun_prop [negativeProjectionFrameVolume]

/-- The ratio `ν(y)` of the volumes of the projections of the frame of `γ` and of the standard
frame to the negative space `y V₋`. Vectors shared by the two flags cancel in it
(`PoincareMap.RealPlace.IsNegativeBasisWithPerfectSubframePairing.volumeRatio_eq`). -/
def volumeRatio (y : 𝔰.G₁) : ℝ :=
  negativeProjectionFrameVolume (γ⁻¹ * y) / negativeProjectionFrameVolume y

lemma volumeRatio_pos (y : 𝔰.G₁) : 0 < volumeRatio γ y :=
  div_pos (negativeProjectionFrameVolume_pos _) (negativeProjectionFrameVolume_pos _)

/-- `volumeRatio` for `γ⁻¹` at the point `γ⁻¹ * y` is the inverse of `volumeRatio` for `γ` at `y`:
exchanging the two frames inverts the ratio. -/
lemma volumeRatio_inv (y : 𝔰.G₁) : volumeRatio γ⁻¹ (γ⁻¹ * y) = (volumeRatio γ y)⁻¹ := by
  rw [volumeRatio, volumeRatio, inv_inv, mul_inv_cancel_left, inv_div]

/-- Exchanging the two frames inverts each projection-volume ratio, so the product of their
inverse powers cancels over any finite set of indices. -/
lemma prod_inv_volumeRatio_pow_mul_inv_translate {ι : Type*} [Fintype ι]
    (g y : ι → 𝔰.G₁) (n : ℕ) :
    (∏ v, ENNReal.ofReal ((volumeRatio (g v) (y v))⁻¹ ^ n)) *
      (∏ v, ENNReal.ofReal ((volumeRatio (g v)⁻¹ ((g v)⁻¹ * y v))⁻¹ ^ n)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  have h_pos := volumeRatio_pos (g v) (y v)
  rw [volumeRatio_inv, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    inv_mul_cancel₀ h_pos.ne', one_pow, ENNReal.ofReal_one]

/-- For a unipotent element `u` that fixes the frame, the ratio for `γ` at the point `u y` is the
ratio for `u⁻¹ γ` at the point `y`. -/
lemma volumeRatio_mul_left {u : 𝔰.G₁} (hu : u ∈ besselU0) (y : 𝔰.G₁) :
    volumeRatio γ (u * y) = volumeRatio (u⁻¹ * γ) y := by
  rw [volumeRatio, volumeRatio, negativeProjectionFrameVolume_mul_left u hu,
    _root_.mul_inv_rev, inv_inv, mul_assoc]

@[fun_prop]
lemma measurable_volumeRatio : Measurable (volumeRatio γ) := by fun_prop [volumeRatio]

/-- For `γ ∈ G₁`, the form `J₁` is negative semidefinite on the span of the frame `γ f`, where
`f = (e₁, …, e_ϱ, z)` is given by the columns of `frameCols`: for any matrix `a` of coefficients,
minus the Gram matrix for `J₁` of the columns of `γ f a` is positive semidefinite. -/
lemma RealPlace.posSemidef_neg_gram_mul_frameCols (γ : 𝔰.G₁) {m : Type} [Finite m]
    (a : Matrix (Fin 𝔰.n) m ℂ) :
    (-((γ.val.val * (𝔰.frameCols * a))ᴴ * 𝔰.J₁ *
      (γ.val.val * (𝔰.frameCols * a)))).PosSemidef := by
  have h_gram : (𝔰.frameCols * a)ᴴ * 𝔰.J₁ * (𝔰.frameCols * a) =
      -((𝔰.zColᴴ * 𝔰.frameCols * a)ᴴ * (𝔰.zColᴴ * 𝔰.frameCols * a)) := by
    simp [J₁_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc, forall_fin_succ',
      inclMatrix_gram_mul_eq_zero, Matrix.sub_mul]
  rw [U.gram_invariant, h_gram, neg_neg]
  exact posSemidef_conjTranspose_mul_self _

/-- Let `X₀` be the positive definite part of the form `J₁`; its basis vectors are the columns of
`definiteCols`, so `definiteColsᴴ * Y` holds the coordinates in `X₀` of the columns of `Y`. If
these columns are orthogonal for `J₁` to the frame `e₁, …, e_ϱ, z`, their Gram matrix for `J₁` is
the Euclidean Gram matrix of their coordinates in `X₀`. -/
lemma RealPlace.gram_definiteCols_mul_eq {m : Type} {Y : Matrix 𝔰.BesselIndex m ℂ}
    (hY : 𝔰.frameColsᴴ * 𝔰.J₁ * Y = 0) :
    (𝔰.definiteColsᴴ * Y)ᴴ * (𝔰.definiteColsᴴ * Y) = Yᴴ * 𝔰.J₁ * Y := by
  obtain ⟨h_eStar, h_z⟩ :
      (∀ (a : Fin 𝔰.ϱ) (l : m), Y (eStar a) l = 0) ∧ ∀ l : m, Y 𝔰.z l = 0 := by
    simpa [← ext_iff, splitGram, middleGram, mul_apply, Matrix.one_apply,
      forall_fin_succ'] using hY
  simp [← Matrix.ext_iff, splitGram, middleGram, mul_apply, Matrix.one_apply, h_eStar,
    h_z]

/-- The left inverse of `frameCols` that vanishes on the orthogonal complement of the negative
space `y V₋`. It gives the coordinates of the projection to `y V₋` in the projected frame. -/
def RealPlace.frameLeftInverse (y : 𝔰.G₁) : Matrix (Fin 𝔰.n) 𝔰.BesselIndex ℂ :=
  (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols)⁻¹ *
    (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val)

lemma RealPlace.frameLeftInverse_mul_frameCols (y : 𝔰.G₁) :
    frameLeftInverse y * 𝔰.frameCols = 1 := by
  simpa [frameLeftInverse, Matrix.mul_assoc] using
    nonsing_inv_mul _ (norm_pos_iff.1 (negativeProjectionFrameVolume_pos y)).isUnit

/-- The ratio is the modulus of the determinant of the projection of `γ f` to `y V₋`, written in
the basis given by the projection of `f`. -/
lemma RealPlace.volumeRatio_eq_norm_det (y : 𝔰.G₁) :
    volumeRatio γ y = ‖(frameLeftInverse y * γ.val.val * 𝔰.frameCols).det‖ := by
  simp [volumeRatio, negativeProjectionFrameVolume, frameLeftInverse, Matrix.mul_assoc, div_eq_inv_mul]

/-- If the vector `frameCols x = γ frameCols x'` lies in the span of the frame `f` and in the span
of `γ f`, then its products with the frame `γ f` are `(0, …, 0, -x' top)`. That is,
`(realFrameGram γ)ᴴ x = Pi.single top (-x' top)`. Here `realFrameGram γ` is the matrix of the
products `h(f_j, γ f_l)` of the frame with its translate by `γ`, and `top` is the index of `z`. Also
the coefficients `x top` and `x' top` of `z` have the same modulus. -/
lemma RealPlace.conjTranspose_realFrameGram_mulVec {γ : 𝔰.G₁} {x x' : Fin 𝔰.n → ℂ}
    (h_shared : γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' = 𝔰.frameCols *ᵥ x) :
    (realFrameGram γ)ᴴ *ᵥ x = Pi.single 𝔰.top (-x' 𝔰.top) ∧ ‖x' 𝔰.top‖ = ‖x 𝔰.top‖ := by
  have h_diagonal (w : Fin 𝔰.n → ℂ) :
      (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) *ᵥ w = Pi.single 𝔰.top (-w 𝔰.top) := by
    ext a
    rw [frameCols_J₁_gram, mulVec_diagonal]
    cases a using lastCases <;> simp
  constructor
  · rw [← h_diagonal, ← U.gram_invariant γ, ← mulVec_mulVec, ← mulVec_mulVec x', h_shared,
      realFrameGram_eq, mulVec_mulVec]
    simp [Matrix.mul_assoc, isHermitian.eq]
  · have h_form : star (γ.val.val *ᵥ 𝔰.frameCols *ᵥ x') ⬝ᵥ
        𝔰.J₁ *ᵥ γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' =
        star (𝔰.frameCols *ᵥ x') ⬝ᵥ 𝔰.J₁ *ᵥ 𝔰.frameCols *ᵥ x' :=
      U.form_mulVec_mulVec γ _ _
    rw [h_shared, form_frameCols_mulVec, form_frameCols_mulVec, neg_inj, Complex.ofReal_inj]
      at h_form
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h_form.symm

/-- An element `y` preserves the form `J₁`, so `J₁ y = (y⁻¹)ᴴ J₁`. -/
lemma RealPlace.J₁_mul_coe (y : 𝔰.G₁) : 𝔰.J₁ * y.val.val = y⁻¹.val.valᴴ * 𝔰.J₁ := by
  simpa using U.form_mul_inv_eq y⁻¹

/-- The columns of `(1 - J₁) * frameCols` lie in the `-1` eigenspace of `J₁`, that is `J₁ * ((1 -
J₁) * frameCols) = -((1 - J₁) * frameCols)`. -/
lemma RealPlace.J₁_mul_one_sub_J₁_mul :
    𝔰.J₁ * ((1 - 𝔰.J₁) * 𝔰.frameCols) = -((1 - 𝔰.J₁) * 𝔰.frameCols) := by
  rw [← Matrix.mul_assoc, mul_sub, mul_one, mul_self, ← Matrix.neg_mul, neg_sub]

/-- An element `y` preserves the form `J₁`, so `J₁ (y⁻¹)ᴴ = y J₁`. -/
lemma RealPlace.J₁_mul_inv_conjTranspose (y : 𝔰.G₁) :
    𝔰.J₁ * y⁻¹.val.valᴴ = y.val.val * 𝔰.J₁ := by
  calc
    _ = 𝔰.J₁ * (y⁻¹.val.valᴴ * 𝔰.J₁) * 𝔰.J₁ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_self, Matrix.mul_one]
    _ = y.val.val * 𝔰.J₁ := by rw [← J₁_mul_coe, ← Matrix.mul_assoc 𝔰.J₁, mul_self, Matrix.one_mul]

/-- The columns of `J₁ Bᴴ`, `B = frameLeftInverse y`, are combinations of the columns of
`y (1 - J₁) frameCols`, which form a basis of the negative space `y V₋`. -/
lemma RealPlace.J₁_mul_frameLeftInverse_conjTranspose (y : 𝔰.G₁) :
    𝔰.J₁ * (frameLeftInverse y)ᴴ = -(y.val.val * ((1 - 𝔰.J₁) * 𝔰.frameCols) *
      (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols)ᴴ⁻¹) := by
  rw [frameLeftInverse, conjTranspose_mul, conjTranspose_mul _ y⁻¹.val.val,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc 𝔰.J₁, J₁_mul_inv_conjTranspose, Matrix.mul_assoc y.val.val,
    J₁_mul_one_sub_J₁_mul, Matrix.mul_neg, Matrix.neg_mul]

/-- Coordinates in the frame `(1 - J₁) * frameCols` of columns of `W` in the negative eigenspace.
The coefficient at `b : Fin ϱ` is the entry of `W` at `e_b`. The last coefficient is half the
entry at `z`. -/
def RealPlace.negativeFrameCoords {m : Type*} (W : Matrix 𝔰.BesselIndex m ℂ) : Matrix (Fin 𝔰.n) m ℂ :=
  of fun a l ↦ lastCases (W 𝔰.z l / 2) (fun b ↦ W (.inl b) l) a

/-- If each column of `W` lies in the `-1` eigenspace of `J₁`, multiplying the negative frame
`(1 - J₁) * frameCols` by `negativeFrameCoords W` reconstructs `W`. -/
lemma RealPlace.negativeFrameCoords_spec {m : Type*} {W : Matrix 𝔰.BesselIndex m ℂ}
    (hW : 𝔰.J₁ * W = -W) :
    W = (1 - 𝔰.J₁) * 𝔰.frameCols * negativeFrameCoords W := by
  obtain ⟨h_eStar, h_X₀, -⟩ : (∀ (b : Fin 𝔰.ϱ) (l : m), W (eStar b) l = -W (.inl b) l) ∧
      (∀ (x : 𝔰.κ) (l : m), W (𝔰.indexX₀ x) l = -W (𝔰.indexX₀ x) l) ∧
      ∀ (b : Fin 𝔰.ϱ) (l : m), W (.inl b) l = -W (eStar b) l := by
    simpa [← ext_iff, J₁_eq, mul_apply, Matrix.one_apply, sum_univ_castSucc] using hW
  have h_X₀_zero (x : 𝔰.κ) (l : m) : W (.inr (.inl (.inl x))) l = 0 := self_eq_neg.1 (h_X₀ x l)
  unfold negativeFrameCoords
  ext b l
  obtain b | (b | ⟨⟩) | b := b <;>
    simp [J₁_eq, mul_apply, Matrix.one_apply, sum_univ_castSucc, h_eStar,
      h_X₀_zero, one_add_one_eq_two, mul_div_cancel₀]

/-- A vector of the negative space `y V₋` is determined by its products for `J₁` with the frame
`f`. Let `B = frameLeftInverse y` be the left inverse of `frameCols` (so `B f = 1`) that vanishes
on the orthogonal complement of `y V₋` for `J₁`. If the columns of `y⁻¹ ω` lie in the `-1`
eigenspace `V₋` of `J₁`, then `ω` is `J₁ Bᴴ` times the matrix `fᴴ J₁ ω` of these products. -/
lemma RealPlace.eq_mul_of_J₁_mul_eq_neg {m : Type} {y : 𝔰.G₁} {ω : Matrix 𝔰.BesselIndex m ℂ}
    (hω : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)) :
    ω = 𝔰.J₁ * (frameLeftInverse y)ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * ω) := by
  -- Write `y⁻¹ ω = (1 - J₁) f a`; both sides equal `y (1 - J₁) f a`.
  let a := negativeFrameCoords (y⁻¹.val.val * ω)
  have ha : y⁻¹.val.val * ω = (1 - 𝔰.J₁) * 𝔰.frameCols * a := negativeFrameCoords_spec hω
  have hω_eq : ω = y.val.val * ((1 - 𝔰.J₁) * 𝔰.frameCols * a) := by
    rw [← ha, ← Matrix.mul_assoc]
    simp
  set M : 𝔰.FrameMatrix := ((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols with hM
  have hM_det : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact (norm_pos_iff.1 (negativeProjectionFrameVolume_pos y)).isUnit.star
  have h_products :
      𝔰.frameColsᴴ * 𝔰.J₁ * (y.val.val * ((1 - 𝔰.J₁) * 𝔰.frameCols * a)) = -(Mᴴ * a) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝔰.J₁, J₁_mul_coe, Matrix.mul_assoc,
      ← Matrix.mul_assoc 𝔰.J₁, J₁_mul_one_sub_J₁_mul, hM]
    simp [Matrix.mul_assoc]
  rw [hω_eq, h_products, J₁_mul_frameLeftInverse_conjTranspose, ← hM, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc _ Mᴴ⁻¹, nonsing_inv_mul_cancel_left _ _ hM_det,
    Matrix.mul_assoc y.val.val]

/-- Let the columns of `inclMatrix ℂ e` be the basis vectors at the indices `e l`, and let `pᴴ`
be a left inverse of this matrix. Suppose that for each other index `b` the matrix `N` maps a
vector `x'` to a vector `x` in the kernel of `pᴴ`, both with last nonzero coefficient at `b`,
that of `x'` equal to `1` and that of `x` of modulus `1`. Then `|det N|` is the modulus of the
determinant of the product of `pᴴ`, `N` and `inclMatrix ℂ e`. -/
lemma RealPlace.norm_det_eq_norm_det_mul_inclMatrix {n m : ℕ} {e : Fin m → Fin n}
    {N : Matrix (Fin n) (Fin n) ℂ} {p : Matrix (Fin n) (Fin m) ℂ} (hp : pᴴ * inclMatrix ℂ e = 1)
    (h_off : ∀ b : Fin n, b ∉ Set.range e → ∃ x x' : Fin n → ℂ, N *ᵥ x' = x ∧ pᴴ *ᵥ x = 0 ∧
      ‖x b‖ = 1 ∧ x' b = 1 ∧ ∀ a : Fin n, a > b → x a = 0 ∧ x' a = 0) :
    ‖N.det‖ = ‖(pᴴ * (N * inclMatrix ℂ e)).det‖ := by
  -- `N` and `M = 1 + (N e - e) pᴴ` differ by two triangular changes of basis.
  let M : Matrix (Fin n) (Fin n) ℂ := 1 + (N * inclMatrix ℂ e - inclMatrix ℂ e) * pᴴ
  have h_col (b : Fin n) : ∃ x x' : Fin n → ℂ, N *ᵥ x' = M *ᵥ x ∧
      ‖x b‖ = 1 ∧ x' b = 1 ∧ ∀ a : Fin n, a > b → x a = 0 ∧ x' a = 0 := by
    by_cases hb : b ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hb
      have h_single : Pi.single (e l) (1 : ℂ) = inclMatrix ℂ e *ᵥ Pi.single l 1 := by
        simp [funext_iff, Matrix.one_apply, Pi.single_apply]
      refine ⟨Pi.single (e l) 1, Pi.single (e l) 1, ?_, by simp, by simp,
        fun a ha ↦ by simp [ha.ne']⟩
      simp only [h_single, mulVec_mulVec, M, Matrix.add_mul, Matrix.mul_assoc, hp, Matrix.one_mul,
        Matrix.mul_one, add_sub_cancel]
    · obtain ⟨x, x', h_map, h_ker, h_lead⟩ := h_off b hb
      exact ⟨x, x', by simp [M, add_mulVec, ← mulVec_mulVec, h_ker, h_map], h_lead⟩
  choose x x' h_eq h_norm h_lead h_above using h_col
  have h_mat : N * (of x')ᵀ = M * (of x)ᵀ := ext_col h_eq
  have hx : ‖(of x).det‖ = 1 := by
    simp [det_of_isLowerTriangular (of x) fun a b hab ↦ (h_above a b hab).1, h_norm]
  have hx' : (of x').det = 1 := by
    simp [det_of_isLowerTriangular (of x') fun a b hab ↦ (h_above a b hab).2, h_lead]
  have h_dets : ‖N.det‖ = ‖M.det‖ := by
    simpa [det_mul, det_transpose, hx, hx'] using congrArg (‖det ·‖) h_mat
  rw [h_dets, det_one_add_mul_comm, Matrix.mul_sub, hp, add_sub_cancel]

end Frame

end PoincareMap

end
