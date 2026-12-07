module

public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameLattice
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.BigCell
public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameDiscriminant
public import KeyTheorems.PoincareMap.Terms.Cells.Terms
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Link coordinates and the stability of the cells

A vector is orthogonal to `A` and `γ A` if the dual-frame coordinates of
`y` and `γ⁻¹ y` vanish. The corresponding middle coordinates describe the link.
Multiplication on either side by Bessel unipotent elements preserves the relevant cell
conditions.

## Main definitions and results

* `linkMatrix_mulVec` gives the middle coordinates of the vector and its inverse translate.
* `mem_link_weylElem_mul_iff` describes the link of an open-cell representative as a graph.

## Relation to the literature

Source: new. Part of the description of the terms of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

section StableCells
open Matrix Fin Fintype PoincareMap.Floors MatrixAlgebra.Floors FloorGroups Sum Function

namespace PoincareMap

variable {F : Type*} [CommRing F] [StarRing F] {𝔰 : Shape} {T : Shape.Form 𝔰 F}

omit [StarRing F] in
/-- The form `T.splitGram` exchanges the first and last blocks of coordinates of `v` and applies `T`
to the middle block. -/
lemma splitGram_mulVec (v : 𝔰.BesselIndex → F) :
    T.splitGram *ᵥ v = (fun a : Fin 𝔰.ϱ ↦ v (eStar a)) ⊕ᵥ
      (T *ᵥ (fun b : 𝔰.MiddleIndex ↦ v (inr (inl b))) ⊕ᵥ fun a : Fin 𝔰.ϱ ↦ v (inl a)) := by
  simp [funext_iff, splitGram, fromBlocks_mulVec, comp_def]

/-- The matrix `linkMatrix γ` sends `t` to the pair of the middle blocks of `t` and of `γ⁻¹ t`. -/
@[simp ↓]
lemma linkMatrix_mulVec {γ : T.G} (t : 𝔰.BesselIndex → F) :
    linkMatrix γ *ᵥ t = (fun b : 𝔰.MiddleIndex ↦ t (inr (inl b))) ⊕ᵥ
      fun b : 𝔰.MiddleIndex ↦ (γ⁻¹.val.val *ᵥ t) (inr (inl b)) := by
  ext (b | b) <;> simp [mulVec_eq_sum, linkMatrix, Matrix.one_apply]

/-- A vector `t` is orthogonal to `A = ⟨e₁, …, e_ϱ⟩` and to `γ A` (so to the span `A + γ A` of the
columns of `isotropicFramePair γ`) iff the last `ϱ` coordinates, those at the `e*_a`, of both `t`
and `γ⁻¹ t` vanish. -/
@[simp ↓]
lemma orthogonal_isotropicFramePair_iff {γ : T.G} {t : 𝔰.BesselIndex → F} :
    t ∈ ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker ↔
      (∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) ∧ ∀ a : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ t) (eStar a) = 0 := by
  -- The products of `t` with the `e_a`, then with the `γ e_a`.
  have h_rows : ((isotropicFramePair γ)ᴴ * T.splitGram) *ᵥ t =
      (fun a : Fin 𝔰.ϱ ↦ (T.splitGram *ᵥ t) (inl a)) ⊕ᵥ
        fun a : Fin 𝔰.ϱ ↦ ((γ.val.valᴴ * T.splitGram) *ᵥ t) (inl a) := by
    simp only [← mulVec_mulVec]
    ext (a | a) <;> simp [mulVec_apply_eq_sum, Matrix.one_apply, apply_ite star]
  -- As `γ` is unitary, `γᴴ` moves onto `t` as `γ⁻¹`; the form then picks the coordinates `eStar a`.
  rw [LinearMap.mem_ker, mulVecLin_apply, h_rows, ← U.form_mul_inv_eq γ, ← mulVec_mulVec]
  simp [-mulVec_mulVec, splitGram_mulVec, funext_iff]

/-- The link in coordinates: a pair `p = (y, y')` of middle vectors is in the link of `γ` iff,
for some `a`, `γ` maps the vector with blocks `(a, y', 0)` to a vector with last two blocks
`(y, 0)`. -/
lemma mem_link {γ : T.G} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → F} :
    p ∈ link γ ↔ ∃ a : Fin 𝔰.ϱ → F, (γ.val.val *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0))) ∘ inr = p ∘ inl ⊕ᵥ 0 := by
  constructor
  · rintro ⟨t, h_orth, rfl⟩
    obtain ⟨ht, hγt⟩ := orthogonal_isotropicFramePair_iff.1 h_orth
    -- The blocks of `γ⁻¹ t` are a free one, the second member of the pair, and `0`.
    have h_blocks : (fun a : Fin 𝔰.ϱ ↦ (γ⁻¹.val.val *ᵥ t) (inl a)) ⊕ᵥ
        ((linkMatrix γ *ᵥ t) ∘ inr ⊕ᵥ 0) = γ⁻¹.val.val *ᵥ t := by
      ext (a | b | a)
      exacts [rfl, by simp, (hγt a).symm]
    refine ⟨fun a ↦ (γ⁻¹.val.val *ᵥ t) (inl a), ?_⟩
    rw [mulVecLin_apply, h_blocks]
    ext (b | a) <;> simp [ht]
  · rintro ⟨a, ha⟩
    refine ⟨γ.val.val *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0)), orthogonal_isotropicFramePair_iff.2
      ⟨fun a' ↦ congrFun ha (inr a'), by simp⟩, ?_⟩
    ext (b | b)
    exacts [by simpa using congrFun ha (inl b), by simp]

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. The condition `HasNormOneCommonFrameTail j γ` says that, for
some `c` with `c c̄ = 1` and every index `a ≥ j`, there are combinations of `f` and of `γ f` that
are equal, have no coefficients above `a`, and have the coefficients `c` and `1` at `a`. If it holds
for `γ`, then it holds for `γ⁻¹`. -/
lemma HasNormOneCommonFrameTail.inv {j : ℕ} {γ : T.G} (h_occurs : HasNormOneCommonFrameTail j γ) :
    HasNormOneCommonFrameTail j γ⁻¹ := by
  -- Apply `γ⁻¹` to the shared vector, exchange the two sides and scale by `star c = c⁻¹`.
  obtain ⟨c, hc, h_shared⟩ := h_occurs
  refine ⟨star c, by simpa [mul_comm] using hc, fun a ha ↦ ?_⟩
  obtain ⟨x, y, hxy, hx_lead, hy_lead, h_above⟩ := h_shared a ha
  have hyx : frameImage 1 *ᵥ y = frameImage γ⁻¹.val.val *ᵥ x := by
    simp [frameImage_mulVec γ.val.val⁻¹, hxy, frameImage_mulVec γ.val.val]
  refine ⟨star c • y, star c • x, ?_, by simp [hy_lead], ?_, fun b hb ↦ by simp [h_above b hb]⟩
  · rw [mulVec_smul, mulVec_smul, hyx]
  · simp [hx_lead, mul_comm, hc]

/-- Let `f = frameImage 1` be the frame `(e₁, …, e_ϱ, z)`, and let `frameImage γ` be its image
`γ f`. Suppose `HasCommonFrameLeadingCoeffsAt γ c 1 a` holds for each index `a ≥ j`: some combination of `f` equals
some combination of `γ f`, with no coefficients above `a` and with coefficients `c` and `1` at `a`.
Then for every `y` there are `x` and `y'` with `frameImage 1 *ᵥ x = frameImage γ *ᵥ y'` and
`y' a = y a` for all `a ≥ j`. -/
lemma BesselSeriesData.exists_frameImage_eq_of_hasCommonFrameLeadingCoeffsAt {γ : T.G} {j : Fin (𝔰.ϱ + 2)} {c : F}
    (h_shared : ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → HasCommonFrameLeadingCoeffsAt γ c 1 a) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' := by
  -- Adjust the next coefficient without changing the already matched tail.
  induction j using reverseInduction with
  | last =>
    exact ⟨0, 0, fun a ha ↦ absurd a.is_lt (not_lt.2 ha), by simp⟩
  | cast j ih =>
    obtain ⟨x, z, hz, hxz⟩ := ih fun a ha ↦ h_shared a (le_of_lt ha)
    obtain ⟨a, b, hab, -, hb, h_above⟩ := h_shared j le_rfl
    let t := y j - z j
    refine ⟨x + t • a, z + t • b, fun k hk ↦ ?_, ?_⟩
    · obtain rfl | hlt : j = k ∨ j < k := eq_or_lt_of_le hk
      · simp [t, hb]
      · simp [hz k hlt, (h_above k hlt).2]
    · simp only [mulVec_add, mulVec_smul, hxz, hab]

/-- Let `γ` satisfy the norm-one pair condition from some `j ≤ ϱ + 1` (for some `c` of norm `1`, the
flags of the frame `f = (e₁, …, e_ϱ, z)` and of `γ f` share a vector with leading coefficients `c`
and `1` at each index `a ≥ j`). Then for every `y` the spans of `f` and `γ f` share a vector whose
coefficients `y'` in `γ f` agree with `y` at the indices `a ≥ j`. -/
lemma BesselSeriesData.exists_frameImage_eq_of_hasNormOneCommonFrameTail {γ : T.G} {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : HasNormOneCommonFrameTail j γ) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' :=
  let ⟨_, _, h_shared⟩ := h_occurs
  exists_frameImage_eq_of_hasCommonFrameLeadingCoeffsAt h_shared y

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. The norm-one pair condition from `j` says that there is
one `c` with `c c̄ = 1` such that, for every index `a ≥ j`, some combination of `f` equals some
combination of `γ f`, both with no coefficients above `a` and with the coefficients `c` and `1` at
`a`. If it holds for `γ` and `u` is in `besselU`, the group of the isometries that are block upper
unitriangular for the basis `e₁, …, e_ϱ`, middle vectors, `e*₁, …, e*_ϱ`, then it holds for
`u γ`. -/
lemma HasNormOneCommonFrameTail.besselU_mul {j : ℕ} {γ u : T.G} (hu : u ∈ besselU)
    (h_occurs : HasNormOneCommonFrameTail j γ) :
    HasNormOneCommonFrameTail j (u * γ) := by
  -- `u` acts on the span of the frame by the unitriangular matrix `frameMatrix u`.
  obtain ⟨c, hc, h_shared⟩ := h_occurs
  refine ⟨c, hc, fun a ha ↦ ?_⟩
  obtain ⟨x, y, hxy, hx_lead, hy_lead, h_above⟩ : ∃ x y : Fin (𝔰.ϱ + 1) → F,
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y ∧ x a = c ∧ y a = 1 ∧
        ∀ b > a, x b = 0 ∧ y b = 0 := h_shared a ha
  -- `x` vanishes above `a`, so `frameMatrix u *ᵥ x` has the same entries as `x` at `a` and above.
  have h_entry (b : Fin (𝔰.ϱ + 1)) (hb : a ≤ b) : (frameMatrix u *ᵥ x) b = x b := by
    have h_off (i : Fin (𝔰.ϱ + 1)) (hi : i ≠ b) : frameMatrix u b i * x i = 0 := by
      obtain h_lt | h_gt := lt_or_gt_of_ne hi
      · simp [frameMatrix_unitriangular hu b i h_lt.le, hi.symm]
      · simp [h_above i (hb.trans_lt h_gt)]
    simp [mulVec_apply_eq_sum, sum_eq_single b h_off, frameMatrix_unitriangular hu b b le_rfl]
  refine ⟨frameMatrix u *ᵥ x, y, ?_, (h_entry a le_rfl).trans hx_lead, hy_lead,
    fun b hb ↦ by simpa only [h_entry b hb.le] using h_above b hb⟩
  calc frameImage 1 *ᵥ frameMatrix u *ᵥ x
    _ = u.val.val *ᵥ frameImage 1 *ᵥ x := by
      simp [← submatrix_mul_besselFrame, frameImage_mulVec u.val.val, hu]
    _ = u.val.val *ᵥ frameImage γ.val.val *ᵥ y := by rw [hxy]
    _ = frameImage (u * γ).val.val *ᵥ y := by
      simp [frameImage_mulVec γ.val.val, frameImage_mulVec (u.val.val * _), Matrix.mul_assoc]

/-- An element of the unipotent group `besselU` fixes the last two blocks of coordinates of a vector
whose last block vanishes. -/
lemma mulVec_apply_inr_of_mem_besselU {u : T.G} (hu : u ∈ besselU) {t : 𝔰.BesselIndex → F}
    (ht : ∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) :
    (u.val.val *ᵥ t) (inr i) = t (inr i) := by
  rcases i with b | a <;> simp [mulVec_apply_eq_sum, apply_inr_of_mem_besselU hu, ht]

/-- Let `u` and `u'` lie in `besselU`, the group of the isometries that are block upper
unitriangular for the basis `e₁, …, e_ϱ`, middle vectors, `e*₁, …, e*_ϱ`, and so induce the identity
on the middle space. Then the link of `u⁻¹ γ u'` is the link of `γ`. -/
lemma BesselSeriesData.link_inv_mul_mul_of_mem_besselU {γ u u' : T.G} (hu : u ∈ besselU)
    (hu' : u' ∈ besselU) : link (u⁻¹ * γ * u') = link γ := by
  -- `t ↦ v *ᵥ t` carries the vectors that define one link to those that define the other.
  have h_le {v w g : T.G} (hv : v ∈ besselU) (hw : w ∈ besselU) : link g ≤ link (v * g * w⁻¹) := by
    rintro _ ⟨t, h_orth, rfl⟩
    obtain ⟨ht, hgt⟩ : (∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) ∧
        ∀ a : Fin 𝔰.ϱ, (g⁻¹.val.val *ᵥ t) (eStar a) = 0 :=
      orthogonal_isotropicFramePair_iff.1 h_orth
    have h_inv : (v * g * w⁻¹)⁻¹.val.val *ᵥ v.val.val *ᵥ t = w.val.val *ᵥ g⁻¹.val.val *ᵥ t := by
      simp [← mulVec_mulVec, inv_mulVec_eq_vec rfl]
    refine ⟨v.val.val *ᵥ t, orthogonal_isotropicFramePair_iff.2 ⟨fun a ↦ ?_, fun a ↦ ?_⟩, ?_⟩
    · rw [mulVec_apply_inr_of_mem_besselU hv ht, ht]
    · rw [h_inv, mulVec_apply_inr_of_mem_besselU hw hgt, hgt]
    · simp only [mulVecLin_apply, linkMatrix_mulVec, h_inv,
        mulVec_apply_inr_of_mem_besselU hv ht, mulVec_apply_inr_of_mem_besselU hw hgt]
  exact le_antisymm (by simpa [mul_assoc] using h_le (g := u⁻¹ * γ * u') hu hu')
    (by simpa using h_le (g := γ) (inv_mem hu) (inv_mem hu'))

/-- Let `D_l` be the leading minors of the frame Gram matrix `S.frameProducts γ`, the matrix of the
products `h(f_b, γ f_l)` of the frame `f = (e₁, …, e_ϱ, z_N)` with its image under `γ`, so that
`S.termDisc γ = |D_{ϱ+1}|² - N² |D_ϱ|²`. The cell of rank `j` consists of the `γ` in `S.G E` such
that: for some `c` with `c c̄ = 1` and every index `a ≥ j`, a combination of `f` equals one of
`γ f`, both with no coefficients above `a` and with `c`, `1` at `a`; `D_j ≠ 0`; and
`S.termDisc γ ≠ 0` exactly if `j = ϱ + 1`. This cell is stable: for `u`, `u'` in the unipotent group
`besselU`, it contains `u⁻¹ γ u'` if and only if it contains `γ`. -/
lemma BesselSeriesData.isStable_hasCellRank {E : Type} [Field E] [CMType E] {S : BesselSeriesData E 𝔰}
    (j : Fin (𝔰.ϱ + 1 + 1)) : S.IsStable {γ : S.G E | S.HasCellRank j γ} := by
  intro u hu u' hu' γ
  -- The norm-one pair condition survives inversion and left multiplication by `besselU`, hence also
  -- right multiplication; the minors and `termDisc` do not change.
  have h_occurs : HasNormOneCommonFrameTail j.val (u⁻¹ * γ * u') ↔ HasNormOneCommonFrameTail j.val γ :=
    ⟨fun h ↦ by simpa [mul_assoc] using ((h.besselU_mul hu).inv.besselU_mul hu').inv, fun h ↦ by
      simpa [mul_assoc] using ((h.besselU_mul (inv_mem hu)).inv.besselU_mul (inv_mem hu')).inv⟩
  have h_minor : leadingMinor (S.frameProducts (u⁻¹ * γ * u')) j =
      leadingMinor (S.frameProducts γ) j := Filling.leadingMinor_frameGram_besselU_mul hu hu' j
  have h_disc : S.termDisc (u⁻¹ * γ * u') = S.termDisc γ :=
    frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu' _
  simp only [Set.mem_ofPred_eq, hasCellRank_iff, h_occurs, h_minor, h_disc]

/-! ### The big cell -/

/-- Over a field `A` with involution, let `T.splitGram` be hermitian and invertible, with isometry
group `T.G`. Let `σ` fix the hyperbolic planes, and let `w_p = weylElem 𝔰.ϱ p` send `e_a` to
`p a • e*_a`. Let `t = T.frameGram σ 𝔰.top 𝔰.top` be the product of the last frame vector `z` with
`σ z`, and let `d` be the product of the first `ϱ` units of `p`. Let `T.frameGram (w_p σ)` be the
matrix of products of the frame `(e₁, …, e_ϱ, z)` with its image under `w_p σ`. Then `frameDisc N`
of this matrix, that is `|D_{ϱ+1}|² - N² |D_ϱ|²` in its leading minors `D_l`, equals
`d d̄ (t t̄ - N²)`. -/
theorem BesselSeriesData.frameDisc_weylElem_mul {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    {σ : T.G} {p : ℕ → Aˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ) (N : A) :
    let t : A := T.frameGram σ 𝔰.top 𝔰.top
    let d : A := ∏ a : Fin 𝔰.ϱ, (p a).val
    frameDisc N (T.frameGram (weylElem 𝔰.ϱ p * σ).val) = d * star d * (t * star t - N ^ 2) := by
  intro t d
  -- The matrix is diagonal, with entries `p a` and `t`.
  have h_det : (T.frameGram (weylElem 𝔰.ϱ p * σ).val).det = d * t := by
    rw [Filling.frameGram_weylElem_mul hσ]
    simp [prod_univ_castSucc, d, t]
  have h_minor : leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) 𝔰.top.castSucc = d := by
    rw [Filling.frameGram_weylElem_mul hσ]
    simp [leadingMinor, submatrix_diagonal, castLE_injective, snoc, d]
  rw [frameDisc, h_det, h_minor, star_mul']
  ring

/-- Over a field with involution, let `T.splitGram` be hermitian and invertible. Let `ρ` fix the
hyperbolic planes, and let `w_r = weylElem 𝔰.ϱ r` send `e_a` to `r a • e*_a`. The link of `w_r ρ` is
the graph of the middle block of `ρ`: a pair lies in it if and only if its first member is the image
of the second under this block. -/
lemma BesselSeriesData.mem_link_weylElem_mul_iff {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    {ρ : T.G} (hρ : ρ ∈ floorGroup 𝔰.ϱ) (r : ℕ → Aˣ)
    {v : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → A} :
    v ∈ link (weylElem 𝔰.ϱ r * ρ) ↔ ρ.val.val.toBlocks₂₂.toBlocks₁₁ *ᵥ (v ∘ inr) = v ∘ inl := by
  -- `mem_link` asks for an `a` with one block of `w_r ρ` sending it to `0`: `a = 0` will do.
  have h_ker (M : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) A) : ∃ a, M *ᵥ a = 0 := ⟨0, mulVec_zero M⟩
  rw [mem_link, Filling.coe_weylElem_mul hρ]
  simp [← elim_add_add, elim_eq_iff, h_ker, fromBlocks_mulVec]

/-- Over a field with involution, let `T.splitGram` be hermitian and invertible. Let `σ`, `τ` fix
the hyperbolic planes, and let `w_p = weylElem 𝔰.ϱ p` send `e_a` to `p a • e*_a`. Then `w_p σ` and
`w_q τ` have the same link exactly when `σ = τ`. -/
theorem BesselSeriesData.link_weylElem_mul_eq_iff {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    {σ τ : T.G} {p q : ℕ → Aˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hτ : τ ∈ floorGroup 𝔰.ϱ) :
    link (weylElem 𝔰.ϱ p * σ) = link (weylElem 𝔰.ϱ q * τ) ↔ σ = τ := by
  -- The link of `w_p σ` is the graph of the middle block of `σ`, and this block determines `σ`.
  constructor
  · intro h_link
    have h_mid : σ.val.val.toBlocks₂₂.toBlocks₁₁ = τ.val.val.toBlocks₂₂.toBlocks₁₁ := by
      refine ext_iff_mulVec.2 fun b ↦ ?_
      -- The pair of `τ b` and `b` lies in the link of `w_q τ`, hence in that of `w_p σ`.
      have h_mem : (τ.val.val.toBlocks₂₂.toBlocks₁₁ *ᵥ b) ⊕ᵥ b ∈ link (weylElem 𝔰.ϱ p * σ) := by
        simp [h_link, mem_link_weylElem_mul_iff hτ]
      simpa using (mem_link_weylElem_mul_iff hσ p).1 h_mem
    refine mul_left_cancel (a := weylElem 𝔰.ϱ p) (Subtype.ext (Units.ext ?_))
    rw [Filling.coe_weylElem_mul hσ, Filling.coe_weylElem_mul hτ, h_mid]
  · rintro rfl
    ext v
    simp [mem_link_weylElem_mul_iff, hσ]

end PoincareMap

end StableCells

end
