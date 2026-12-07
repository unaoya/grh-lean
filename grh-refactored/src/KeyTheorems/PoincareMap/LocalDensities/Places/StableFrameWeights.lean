module

public import KeyTheorems.PoincareMap.LocalDensities.Places.QuadricPlancherel
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Stable products and depth weights of frame vectors

Two points jointly determine the stable products of each frame vector. The inverse
volume of this set measures depth. For an initial segment of the frame, the depth
weight combines the corresponding volumes.

## Main definitions and results

* `IsShortFrom.isStable` gives stability for vectors orthogonal to the earlier frame.
* `depthWeight_succ` adds the next volume factor and `invDepthWeight_mul_left` gives invariance.
* `measurable_depthWeight` and `measurable_invDepthWeight` give measurability.

## Relation to the literature

Source: new. Depth weights of frame vectors for the local densities of the Poincaré map estimate,
shown for this proof.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {g x y σ ξ : T.G}

namespace PlaceData

/-- A vector ω orthogonal to the e_b, b < l, and short from the points g and g' (the pair
(g⁻¹ ω, g'⁻¹ ω) is close) is stable at g and g', with the same lift at both points. -/
lemma IsShortFrom.isStable {l : ℕ} {g' : T.G} {ω : 𝔰.BesselIndex → A} (h : F.IsShortFrom g g' ω)
    (h_orth : IsOrthogonalBelow l ω) : F.IsStable l g g' ω :=
  ⟨h_orth, ω, .refl l ω, h⟩

/-- The sets 𝔡_a = `F.stableProducts a x y` form an open family in (x, y). -/
lemma isOpen_setOf_mem_stableProducts : IsOpen
  {((x, y), c) : (T.G × T.G) × A | c ∈ F.stableProducts a x y} := by
  refine isOpen_iff_eventually.2 ?_
  rintro ⟨⟨x, y⟩, c⟩ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, hc⟩
  -- Keep both lifts but move their coordinate at `e*_a`: being close is an open condition.
  obtain ⟨h_open_pairs, -, -⟩ := F.isOpen_closePairs_and_zero_mem_and_isCompact_closure
  have h_open : IsOpen {r : (T.G × T.G) × A | ((r.1.1⁻¹ : T.G) *ᵥ update w (eStar a) r.2,
      ((r.1.1 * r.1.2)⁻¹ : T.G) *ᵥ update w' (eStar a) r.2) ∈ F.closePairs} :=
    h_open_pairs.preimage (by fun_prop)
  have hc' : w' (eStar a) = c := (h_congr.apply_eStar a.is_lt.le a).trans hc
  have h_mem : ((x⁻¹ : T.G) *ᵥ update w (eStar a) c,
      ((x * y)⁻¹ : T.G) *ᵥ update w' (eStar a) c) ∈ F.closePairs := by
    rwa [update_eq_self_iff.2 hc.symm, update_eq_self_iff.2 hc'.symm]
  filter_upwards [h_open.mem_nhds h_mem] with r hr
  exact ⟨update w (eStar a) r.2,
    ⟨h_orth.update_eStar le_rfl _, _, h_congr.update (eStar a) _, hr⟩, by simp⟩

/-- The set 𝔡_a = `F.stableProducts a x y` of the points x and x y does not change when both points
are moved by an element ξ of R^(a+1) = `partialUnitriangularGroup (a + 1)`. -/
lemma stableProducts_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.stableProducts a (ξ * x) y = F.stableProducts a x y := by
  -- Move both lifts of a stable vector by `ξ`.
  have h_subset {ξ x : T.G} (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
      F.stableProducts a x y ⊆ F.stableProducts a (ξ * x) y := by
    rintro _ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, rfl⟩
    have h_close_mul : ((ξ * x)⁻¹.val.val *ᵥ ξ.val.val *ᵥ w,
        (ξ * x * y)⁻¹.val.val *ᵥ ξ.val.val *ᵥ w') ∈ F.closePairs := by
      simpa [mul_assoc] using h_close
    have h_stable : F.IsStable a (ξ * x) (ξ * x * y) (ξ.val.val *ᵥ w) :=
      ⟨h_orth.mulVec hξ a.val.le_succ, ξ.val.val *ᵥ w',
        h_congr.mulVec hξ a.val.le_succ a.is_lt.le, h_close_mul⟩
    exact ⟨_, h_stable, partialUnitriangularGroup_mulVec_eStar hξ a.val.lt_succ_self h_orth⟩
  refine Subset.antisymm ?_ (h_subset hξ)
  simpa using h_subset (x := ξ * x) (inv_mem hξ)

/-- The set 𝔡_a of the points x and y, which is `F.stableProducts a x (x⁻¹ * y)`, does not change
when y alone is moved by an element ν of U_(<a) = `unipotentBelow a`. -/
lemma stableProducts_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.stableProducts a x (x⁻¹ * (ν * y)) = F.stableProducts a x (x⁻¹ * y) := by
  -- Replace the lift `w'` at the second point by `ν w'`.
  have h_subset {ν y : T.G} (hν : ν ∈ unipotentBelow a) :
      F.stableProducts a x (x⁻¹ * y) ⊆ F.stableProducts a x (x⁻¹ * (ν * y)) := by
    rintro _ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, rfl⟩
    have h_orth' : IsOrthogonalBelow a w' := h_orth.of_congrBelow h_congr a.is_lt.le
    have h_congr_mul : CongrBelow a w (ν *ᵥ w') := h_congr.trans (h_orth'.congrBelow_mulVec hν)
    exact ⟨w, ⟨h_orth, ν *ᵥ w', h_congr_mul, by simpa using h_close⟩, rfl⟩
  refine Subset.antisymm ?_ (h_subset hν)
  simpa using h_subset (y := ν * y) (inv_mem hν)

/-- For all x, y in the unitary group `T.G`, the subset 𝔡_a = `F.stableProducts a x y` of A has
nonzero finite volume. -/
@[simp]
lemma volume_stableProducts_ne_zero_ne_top :
    volume (F.stableProducts a x y) ≠ 0 ∧ volume (F.stableProducts a x y) ≠ ∞ := by
  -- The set is open, contains `0`, and lies in a continuous image of the compact closure of the set
  -- of close pairs.
  obtain ⟨-, h_zero_mem, h_compact_pairs⟩ := F.isOpen_closePairs_and_zero_mem_and_isCompact_closure
  have h_open : IsOpen (F.stableProducts a x y) :=
    isOpen_setOf_mem_stableProducts.preimage (.prodMk_right (x, y))
  have h_zero : F.IsShortFrom x (x * y) 0 := by
    simpa [IsShortFrom, Prod.mk_zero_zero] using h_zero_mem
  have h_nonempty : (F.stableProducts a x y).Nonempty :=
    ⟨0, 0, h_zero.isStable fun _ _ ↦ rfl, rfl⟩
  let f : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) → A :=
    fun w ↦ (x *ᵥ w.1 : 𝔰.BesselIndex → A) (eStar a)
  have h_compact : IsCompact (f '' closure F.closePairs) := h_compact_pairs.image (by fun_prop)
  have h_subset : F.stableProducts a x y ⊆ f '' closure F.closePairs := by
    rintro _ ⟨w, ⟨-, w', -, h_close⟩, rfl⟩
    exact ⟨_, subset_closure h_close, by simp [f]⟩
  exact ⟨h_open.measure_ne_zero _ h_nonempty,
    measure_ne_top_of_subset h_subset h_compact.measure_ne_top⟩

/-- The depth, the inverse of the volume of 𝔡_a, is nonzero. -/
lemma invStableProductVolume_ne_zero : F.invStableProductVolume a x y ≠ 0 :=
  ENNReal.inv_ne_zero.2 volume_stableProducts_ne_zero_ne_top.right

/-- The depth, the inverse of the volume of 𝔡_a, is finite. -/
lemma invStableProductVolume_ne_top : F.invStableProductVolume a x y ≠ ∞ :=
  ENNReal.inv_ne_top.2 volume_stableProducts_ne_zero_ne_top.left

/-- The depth of e_a at the points x and x y does not change when both points are moved by an
element ξ of `partialUnitriangularGroup (a + 1)`. -/
lemma invStableProductVolume_mul_left (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) :
    F.invStableProductVolume a (ξ * x) y = F.invStableProductVolume a x y := by
  rw [invStableProductVolume, invStableProductVolume, stableProducts_mul_left hξ]

/-- The depth of e_a at the points x and y does not change when y alone is moved by an element ν
of `unipotentBelow a`. -/
lemma invStableProductVolume_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.invStableProductVolume a x (x⁻¹ * (ν * y)) = F.invStableProductVolume a x (x⁻¹ * y) := by
  rw [invStableProductVolume, invStableProductVolume, stableProducts_unipotentBelow_mul hν]

lemma le_invStableProductVolume_iff {D : ℝ≥0∞} : D ≤ F.invStableProductVolume a x y ↔ volume (F.stableProducts a x y) ≤ D⁻¹ :=
  ENNReal.le_inv_iff_le_inv

/-- The depth of e_a is a measurable function of the pair (x, y). -/
@[fun_prop] lemma measurable_invStableProductVolume : Measurable ↿(F.invStableProductVolume a) :=
  (measurable_measure_prodMk_left isOpen_setOf_mem_stableProducts.measurableSet).inv

open U in
/-- Let X' be the span of the columns of `F.orthonormalPart`, and let W be the set of common vectors
for g, x and v: the w in X' killed by the rows of v and short from g and g x. Let φ(u) bound the
inverse volume of ⟨u, W⟩, and let σ move W to vectors orthogonal to the e_b, b < a. Then the depth
of e_a at σ g and σ g x, the inverse volume of `F.stableProducts a (σ * g) x`, is at most φ(y_X),
where y = σ⁻¹ e_a = `orbitPoint a.castSucc σ` and y_X is the vector of the products of the basis
vectors of X' with y. -/
lemma IsCommonBound.invStableProductVolume_le {v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A}
    {φ : (F.FreeIndex → A) → ℝ≥0∞} {Λ : ℝ≥0∞} {S : Size T}
    (hφ : F.IsCommonBound S Λ (F.commonVectors g x v) φ)
    (h_orth : ∀ w ∈ F.commonVectors g x v,
      IsOrthogonalBelow a (σ *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A)) :
    F.invStableProductVolume a (σ * g) x ≤ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) := by
  -- For a common vector `w`, the vector `σ w` is stable, and `⟨e_a, σ w⟩ = ⟨y, w⟩`.
  have h_mem (w : F.FreeIndex → A) (hw : w ∈ F.commonVectors g x v) :
      star (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) ⬝ᵥ w ∈
        F.stableProducts a (σ * g) x := by
    have h_short : F.IsShortFrom (σ * g) (σ * g * x) (σ *ᵥ F.orthonormalPart *ᵥ w) := by
      obtain ⟨-, hw_short⟩ := hw
      simpa [IsShortFrom, mul_assoc] using hw_short
    have h_frame : σ *ᵥ orbitPoint a.castSucc σ = Pi.single (𝔰.besselFrame a.castSucc) 1 :=
      orbitPoint_eq_iff.1 rfl
    have h_form : (σ *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A) (eStar a) =
        star (orbitPoint a.castSucc σ) ⬝ᵥ T.splitGram *ᵥ F.orthonormalPart *ᵥ w := by
      rw [← form_mulVec_mulVec σ, h_frame]
      simp [-mulVec_mulVec]
    refine ⟨_, h_short.isStable (h_orth w hw), h_form.trans ?_⟩
    simp only [star_mulVec_dotProduct, conjTranspose_conjTranspose,
      IsHermitianUnit.conjTranspose_eq]
  refine le_trans ?_ (hφ.inv_volume_le _)
  rw [invStableProductVolume]
  gcongr
  rintro _ ⟨w, hw, rfl⟩
  exact h_mem w hw

/-- The weight of length a + 1 is the weight of length a times depth^(-s) of e_a, where
s = `F.volumeExponent`. -/
lemma depthWeight_succ :
    F.depthWeight (a + 1) x y = F.depthWeight a x y * (F.invStableProductVolume a x y)⁻¹ ^ F.volumeExponent := by
  simp [depthWeight, filter_gt_eq_Iio, prod_Iio_mul_eq_prod_Iic, filter_ge_eq_Iic]

/-- The weight of length j, the product of the powers depth^(-s), is nonzero and finite. -/
@[simp] lemma depthWeight_ne_zero_and_ne_top :
    F.depthWeight j x y ≠ 0 ∧ F.depthWeight j x y ≠ ∞ := by
  simp [depthWeight, invStableProductVolume_ne_zero, invStableProductVolume_ne_top, prod_ne_top, prod_eq_zero_iff]

/-- The quotient of the weights of lengths a and a + 1 is the s-th power of the depth of e_a, where
s = `F.volumeExponent`. -/
lemma depthWeight_div_succ :
    F.depthWeight a x y / F.depthWeight (a + 1) x y = F.invStableProductVolume a x y ^ F.volumeExponent := by
  simp [depthWeight_succ, division_def, ENNReal.mul_inv, ENNReal.mul_inv_cancel_left,
    ENNReal.inv_pow]

/-- The weight of length j at the points x and x y does not change when both points are moved by an
element ξ of `partialUnitriangularGroup j`. -/
@[simp] lemma depthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.depthWeight j (ξ * x) y = F.depthWeight j x y := by
  refine prod_congr rfl fun a ha ↦ ?_
  have h_succ : ξ ∈ partialUnitriangularGroup (a + 1) := by grind
  rw [invStableProductVolume_mul_left h_succ]

/-- The function `F.invDepthWeight j x`, the inverse of the weight of length j on the points near at
j and zero elsewhere, is left invariant under `partialUnitriangularGroup j`. -/
@[simp]
lemma invDepthWeight_mul_left (h : ξ ∈ partialUnitriangularGroup j) :
    F.invDepthWeight j x (ξ * g) = F.invDepthWeight j x g := by
  classical
  simp [invDepthWeight, indicator, h]

end PlaceData

/-- The weight of length j is a measurable function of the pair (x, y). -/
@[fun_prop] lemma measurable_depthWeight : Measurable ↿(F.depthWeight j) := by
  simpa only [HasUncurry.uncurry, hasUncurryInduction, hasUncurryBase, id, depthWeight,
    Pi.inv_apply] using
    (measurable_prod (univ.filter (fun a : Fin 𝔰.ϱ ↦ a.val < j)) fun a _ ↦
      (F.measurable_invStableProductVolume (a := a)).inv.pow_const F.volumeExponent)

/-- The function `F.invDepthWeight j x`, the inverse of the weight of length j on the points near at
j and zero elsewhere, is measurable. -/
@[fun_prop]
lemma PlaceData.measurable_invDepthWeight : Measurable (F.invDepthWeight j x) :=
  .indicator (by fun_prop) measurableSet_isNear

end PoincareMap.Floors
