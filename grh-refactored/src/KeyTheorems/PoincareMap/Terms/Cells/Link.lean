module

public import KeyTheorems.PoincareMap.Terms.Cells.LinkIsometry
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# The link on moved frame vectors and the term discriminant

The link sends a combination of moved frame vectors with frame products supported
at the last index to a vector along `z⁺`.

## Main definitions and results

* `standardFrameCoordsOfMovedFrame` reads the moved combination in the standard frame.
* `termDisc_eq_zero_iff` characterizes the vanishing of the term discriminant by the
  two frames sharing a nonzero vector.

## Relation to the literature

Source: new. Part of the description of the terms of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

open Matrix Module Fin Sum Function

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-! ### The link on the second frame, and the vanishing of `termDisc` -/

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`, and let `γ` lie in
`S.G E`. The columns of `frameImage γ` are the images under `γ` of the frame
`f = (e_1, …, e_ϱ, z_N)`. Let their combination `y = γ f · c` have the products `(0, …, 0, c')` with
`f`. Let `y₀` be the `X₀`-part of `y` and `c_z = c 𝔰.top` the last coefficient. Then
`linkIsometry γ`, the isometry of `X₀ ⊥ E z⁺` read off from the link of `γ`, where `z⁺` has the norm
`N`, sends `y₀ + c_z z⁺` to `-(c' / N) z⁺`. -/
theorem linkIsometry_frameImage_mulVec {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    linkIsometry γ (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) =
      (0 : 𝔰.κ → E) ⊕ᵥ fun _ : Unit ↦ -(c' / S.N) := by
  -- The classes of `y` and `γ⁻¹ y = f · c` are `y₀ - (c' / N) z_N` and `c_z z_N`.
  set y : 𝔰.BesselIndex → E := frameImage γ *ᵥ c with hy
  have h_coord : y 𝔰.z = -(c' / S.N) := by
    simp [← neg_mul_frameImage_mulVec_z_eq h_products, hy, neg_div, S.N_prime.ne_zero]
  have h_inv : γ⁻¹.val.val *ᵥ y = init c ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) ⊕ᵥ 0) := by
    simp [← frameImage_one_mulVec, hy, frameImage_mulVec γ.val.val]
  have h_perp : y ∈ isotropicPerp γ := mem_isotropicPerp.2
    ⟨frameImage_mulVec_eStar_eq_zero h_products, fun a ↦ congrFun h_inv (eStar a)⟩
  have h_image := linkIsometry_linkSource (linkMatrix_mulVec_mem_link h_perp)
  rwa [linkSource_linkMatrix_mulVec, linkTarget_linkMatrix_mulVec, h_inv, h_coord] at h_image

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`, and let `γ ∈ S.G E`. Let
`y = frameImage γ *ᵥ c` be a combination of the image `γ f` of the frame `f = (e_1, …, e_ϱ, z)`
whose products with `f`, the vector `S.frameProducts γ *ᵥ c`, are `(0, …, 0, c')`. Let
`y₀ = y ∘ 𝔰.indexX₀` be the part of `y` in the definite summand `X₀`, and `c_z = c 𝔰.top` the
coefficient at `z`. Then `N ⟨y₀, y₀⟩ = c' c̄' - N² c_z c̄_z`. -/
theorem mul_dotProduct_comp_indexX₀_eq_sub {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    S.N * (star ((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⬝ᵥ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) =
      c' * star c' - S.N ^ 2 * (c 𝔰.top * star (c 𝔰.top)) := by
  set y₀ : 𝔰.κ → E := (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀
  have hN : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  have h_norm : S.N * (star (c' / S.N) * (c' / S.N)) =
      star y₀ ⬝ᵥ y₀ + S.N * (star (c 𝔰.top) * c 𝔰.top) := by
    let a : 𝔰.MiddleIndex → E := y₀ ⊕ᵥ fun _ : Unit ↦ c 𝔰.top
    have h_form : star (linkIsometry γ a) ⬝ᵥ S.positiveMiddleGram *ᵥ linkIsometry γ a =
        star a ⬝ᵥ S.positiveMiddleGram *ᵥ a := dotProduct_positiveMiddleGram_mulVec_linkIsometry γ a a
    rw [linkIsometry_frameImage_mulVec h_products, dotProduct_positiveMiddleGram_mulVec_eq_sum_add,
      dotProduct_positiveMiddleGram_mulVec_eq_sum_add] at h_form
    simpa [a, dotProduct] using h_form
  rw [star_div₀, star_natCast] at h_norm
  field_simp at h_norm
  linear_combination -h_norm

/-- The restriction of `frameImage γ *ᵥ c` to the coordinates of the standard frame.
The name `movedFrameCoords` referred to reading the moved frame combination in the fixed frame. -/
def standardFrameCoordsOfMovedFrame (γ : S.G E) (c : Fin (𝔰.ϱ + 1) → E) :
    Fin (𝔰.ϱ + 1) → E :=
  standardFrameCoords (frameImage γ *ᵥ c)

/-- When the products with the standard frame are supported at the last index, the coordinates
recover the moved combination if its `X₀` component vanishes. -/
lemma frameImage_standardFrameCoordsOfMovedFrame {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c')
    (h_zero : (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0) :
    frameImage 1 *ᵥ standardFrameCoordsOfMovedFrame γ c = frameImage γ *ᵥ c := by
  have h_middle (i : 𝔰.κ) : (frameImage γ *ᵥ c) (𝔰.indexX₀ i) = 0 := congrFun h_zero i
  simp [standardFrameCoordsOfMovedFrame, standardFrameCoords, ↓frameImage_one_mulVec, init,
    frameImage_mulVec_eStar_eq_zero h_products, h_middle, funext_iff]

/-- Let `f = (e_1, …, e_ϱ, z)` be the frame and let `y = γ f · c` have the products
`S.frameProducts γ *ᵥ c = (0, …, 0, c')` with `f`. Then `y` is a combination of `f` if and only if
its `X₀`-part vanishes. -/
lemma exists_frameImage_eq_iff {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    (∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ c) ↔
      (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    simp [← hx, ↓frameImage_one_mulVec, funext_iff]
  · exact fun h_zero ↦ ⟨standardFrameCoordsOfMovedFrame γ c, frameImage_standardFrameCoordsOfMovedFrame h_products h_zero⟩

/-- Let `f = (e_1, …, e_ϱ, z)` be the frame. If `y = frameImage γ *ᵥ c` is orthogonal to the whole
frame `f`, that is `S.frameProducts γ *ᵥ c = 0`, then `y` equals `frameImage 1 *ᵥ x` for some `x`,
so it is a combination of `f`. -/
lemma standardFrameCoordsOfMovedFrame_spec {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E}
    (h_ker : S.frameProducts γ *ᵥ c = 0) :
    frameImage 1 *ᵥ standardFrameCoordsOfMovedFrame γ c = frameImage γ *ᵥ c := by
  have h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top 0 := by rw [h_ker, Pi.single_zero]
  -- The link isometry sends `y₀ + c_z z⁺` to `0`, so this vector and its `X₀`-part `y₀` vanish.
  have h_zero : (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) = 0 :=
    (linkIsometry γ).map_eq_zero_iff.1
      (by simp [linkIsometry_frameImage_mulVec h_products, funext_iff])
  exact frameImage_standardFrameCoordsOfMovedFrame h_products (funext fun i ↦ congrFun h_zero (inl i))

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`. Let `f = frameImage 1` be
the frame `(e_1, …, e_ϱ, z)`, and let `frameImage γ` be its image `γ f`. Let `δ` be the determinant
of the matrix of products of `f` with `γ f`, and `δ'` its leading minor of size `ϱ`. Then
`S.termDisc γ = |δ|² - N² |δ'|²` vanishes if and only if there are coefficient vectors `x` and
`y ≠ 0` with `frameImage 1 *ᵥ x = frameImage γ *ᵥ y`. -/
lemma termDisc_eq_zero_iff_exists {γ : S.G E} :
    S.termDisc γ = 0 ↔
      ∃ x y : Fin (𝔰.ϱ + 1) → E, y ≠ 0 ∧ frameImage 1 *ᵥ x = frameImage γ *ᵥ y := by
  by_cases h_det : (S.frameProducts γ).det = 0
  · -- Here `termDisc γ = 0`, and a nonzero vector of the kernel is shared.
    obtain ⟨y, hy, h_ker⟩ := exists_mulVec_eq_zero_iff.2 h_det
    exact iff_of_true ((termDisc_pos_or_eq_zero γ).resolve_left fun h ↦ h.2 h_det)
      ⟨standardFrameCoordsOfMovedFrame γ y, y, hy, standardFrameCoordsOfMovedFrame_spec h_ker⟩
  -- The last column `c` of the adjugate has the products `(0, …, 0, δ)` and the last entry `δ'`,
  -- so `termDisc γ` is `N ⟨y₀, y₀⟩` for the `X₀`-part `y₀` of `γ f · c`.
  let c := (S.frameProducts γ).adjugate.col 𝔰.top
  obtain ⟨h_products, hc_top⟩ :
      S.frameProducts γ *ᵥ c = Pi.single 𝔰.top (S.frameProducts γ).det ∧
        c 𝔰.top = leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
    adjugate_col_last_spec (S.frameProducts γ)
  have h_disc : S.termDisc γ = 0 ↔ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0 := by
    rw [termDisc, frameDisc, ← hc_top, ← mul_dotProduct_comp_indexX₀_eq_sub h_products,
      mul_eq_zero_iff_left (Nat.cast_ne_zero.2 S.N_prime.ne_zero)]
    refine ⟨fun h_norm ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, dotProduct_zero]⟩
    -- The space `X₀` is positive.
    have h_zero : (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ 0 : 𝔰.MiddleIndex → E) = 0 := by
      refine eq_zero_of_positiveMiddleGram_form_eq_zero (S := S) ?_
      rw [dotProduct_positiveMiddleGram_mulVec_eq_sum_add]
      simpa [dotProduct] using h_norm
    exact congrFun h_zero (inl i)
  rw [h_disc]
  constructor
  · intro h_zero
    obtain ⟨x, hx⟩ := (exists_frameImage_eq_iff h_products).2 h_zero
    exact ⟨x, c, fun h ↦ h_det (by simpa [h, eq_comm] using h_products), hx⟩
  · -- The coefficients `y` of a shared vector are a multiple of `c`.
    rintro ⟨x, y, hy, hxy⟩
    have h_products' := frameProducts_mulVec_of_frameImage_eq hxy
    let t : E := -S.N * x 𝔰.top / (S.frameProducts γ).det
    have h_multiple : y = t • c := by
      apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h_det))
      rw [h_products', mulVec_smul, h_products, ← Pi.single_smul, smul_eq_mul,
        div_mul_cancel₀ _ h_det]
    have h_zero : (frameImage γ *ᵥ y) ∘ 𝔰.indexX₀ = 0 :=
      (exists_frameImage_eq_iff h_products').1 ⟨x, hxy⟩
    rwa [h_multiple, mulVec_smul, Pi.smul_comp,
      smul_eq_zero_iff_right fun ht ↦ hy (by rw [h_multiple, ht, zero_smul])] at h_zero

/-- The vectors `γ e_1, …, γ e_ϱ, γ z`, the columns of `frameImage γ`, are linearly independent. -/
lemma frameImage_mulVec_eq_zero_iff {γ : S.G E} {y : Fin (𝔰.ϱ + 1) → E} :
    frameImage (𝔰 := 𝔰) γ *ᵥ y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
  have h_one : frameImage 1 *ᵥ y = 0 :=
    mulVec_injective_of_isUnit γ.val.isUnit (by rw [← frameImage_mulVec, h, mulVec_zero])
  -- The columns of `frameImage 1` are distinct standard basis vectors.
  exact funext fun a ↦ by simpa [mulVec, dotProduct, Matrix.one_apply,
    besselFrame_injective.eq_iff] using congrFun h_one (𝔰.besselFrame a)

/-- The quantity `S.termDisc γ`, formed from the last two leading minors of the matrix of products
of the frame `f = (e_1, …, e_ϱ, z)` with `γ f`, vanishes if and only if the spans of `f` and of
`γ f` have a nonzero intersection. -/
theorem termDisc_eq_zero_iff {γ : S.G E} :
    S.termDisc γ = 0 ↔ colSpan (frameImage 1) ⊓ colSpan (frameImage γ.val.val) ≠ ⊥ := by
  rw [termDisc_eq_zero_iff_exists, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, y, hy, hxy⟩
    exact ⟨frameImage γ *ᵥ y, ⟨⟨x, hxy⟩, ⟨y, rfl⟩⟩, frameImage_mulVec_eq_zero_iff.not.2 hy⟩
  · rintro ⟨t, ⟨⟨x, hxy⟩, ⟨y, rfl⟩⟩, h_ne⟩
    exact ⟨x, y, frameImage_mulVec_eq_zero_iff.not.1 h_ne, hxy⟩

end PoincareMap.BesselSeriesData

end
