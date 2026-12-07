module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic
public import KeyTheorems.PoincareMap.Terms.Cutoffs.ReducedPoints
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# Short vectors and uniqueness for near frames

A near frame of fixed cell rank gives short vectors in the anisotropic
part. The lattice condition forces these vectors to vanish. Two near
terms with the same frame then give the same representative.

## Relation to the literature

Source: new. Part of the count of near terms of the Poincaré map estimate, shown for this proof.
-/

/-!
## Short vectors of terms with a cell rank, and near terms with equal frames

Throughout, "`γ` has cell rank `j`" means `S.HasCellRank j γ` (this is not the level `M = S.M`). In
this section only `IsNearCellRepresentativeWithBesselFactor.eq_of_frameImage_eq` assumes `S.HasLevelAndSizeBounds`, and no lemma assumes
a primitive 5040th root of unity in `E`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

section MiddleRelation

open Matrix Finset Pointwise Fin

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
  {c : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

/-- Let `γ` have cell rank `j` (`HasCellRank`), let `Z = S.frameProducts γ` be the matrix of
products of the frame `f` with `γ f`, and let `k` be the last index or `j ≤ k`. The combination `y`
of the frame `γ f` with the coefficients of column `k` of `(paddedLeadingRows j Z)⁻¹` has (a) no
coordinates along the isotropic vectors `e*_a` dual to the `e_a` and (b) an `X₀`-part of squared
length at most `1/5` under the embedding `Φ v` of every infinite place `v`. -/
lemma HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le (h : S.HasCellRank j γ)
    (k : Fin (𝔰.ϱ + 1)) (hk : k.val < j → k = 𝔰.top) :
    let y : 𝔰.BesselIndex → E := frameImage γ *ᵥ col (paddedLeadingRows j (S.frameProducts γ))⁻¹ k
    -- (a)
    (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧
    -- (b)
    ∀ v : NumberField.InfinitePlace E, 5 * ∑ i : 𝔰.κ, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 ≤ 1 := by
  intro y
  obtain hjk | hkj := le_or_gt j.val k.val
  · -- For `j ≤ k` the vector is in the span of the standard frame, where these coordinates vanish.
    have hw := h.paddedInverseMovedFrameCoords_spec hjk
    simp [y, ← hw, frameImage_one_mulVec]
  · -- Otherwise `k` is the last index and `paddedLeadingRows j Z = Z`, so `Z` maps the column to the
    -- last basis vector. Then `N` times the sum is `1` minus a square, and `5 ≤ N`.
    obtain rfl : k = 𝔰.top := hk hkj
    let x : Fin (𝔰.ϱ + 1) → E := col (paddedLeadingRows j (S.frameProducts γ))⁻¹ 𝔰.top
    have h_padded : paddedLeadingRows j (S.frameProducts γ) = S.frameProducts γ := by
      ext a l
      simp [paddedLeadingRows, a.is_le.trans_lt hkj]
    have hZ : S.frameProducts γ *ᵥ x = Pi.single 𝔰.top 1 := by
      nth_rw 1 [← h_padded]
      simp only [x]
      rw [← mulVec_single_one, mulVec_mulVec, h.paddedLeadingRows_mul_inv, one_mulVec]
    refine ⟨frameImage_mulVec_eStar_eq_zero hZ, fun v ↦ ?_⟩
    calc 5 * ∑ i, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 ≤ S.N * ∑ i, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 := by
          grw [S.five_le_N]
      _ = ‖Φ v 1‖ ^ 2 - (S.N * ‖Φ v (x 𝔰.top)‖) ^ 2 :=
          mul_sum_norm_sq_frameImage_mulVec_eq hZ v
      _ ≤ 1 := by simp [mul_nonneg]

/-- Let `l` be a matrix over `E` whose columns are vectors of `X₀` in the lattice of the class `c`
(their lattice coordinates `S.classCoordX₀ c * l` are integral). If column `i` has squared length
below `1` at every infinite place, it is zero. -/
lemma col_eq_zero_of_norm_lt_one {n : Type} {l : Matrix 𝔰.κ n E}
    (hl_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l)) {i : n}
    (h_short : ∀ v : NumberField.InfinitePlace E, ∑ a : 𝔰.κ, ‖Φ v (l a i)‖ ^ 2 < 1) :
    l.col i = 0 := by
  -- The hermitian norm of column `i` is an algebraic integer whose conjugates all have absolute
  -- value below `1`, so it is `0`; and the form is definite on `X₀`.
  let w : 𝔰.κ ⊕ Unit → E := l.col i ⊕ᵥ 0
  have h_form : star w ⬝ᵥ S.ratMiddle E *ᵥ w = (lᴴ * l) i i := by
    simp [w, dotProduct, mulVec, middleGram, Matrix.one_apply, Matrix.mul_apply]
  have h_int : IsIntegral ℤ ((lᴴ * l) i i) :=
    isIntegral_conjTranspose_mul_of_classCoords hl_int hl_int i i
  have h_small (v : NumberField.InfinitePlace E) : ‖Φ v ((lᴴ * l) i i)‖ < 1 :=
    calc _ = ‖∑ k, star (Φ v (l k i)) * Φ v (l k i)‖ := by simp [Matrix.mul_apply]
      _ ≤ ∑ k, ‖star (Φ v (l k i)) * Φ v (l k i)‖ := norm_sum_le _ _
      _ < 1 := by simpa [← sq] using h_short v
  have hw : w = 0 :=
    S.eq_zero_of_ratMiddle_form_eq_zero w rfl
      (h_form.trans (eq_zero_of_forall_norm_lt_one h_int h_small))
  exact funext fun a ↦ congrFun hw (.inl a)

/-- Let `S` satisfy the standing hypotheses `S.HasLevelAndSizeBounds` on the level and the sizes. Let `u` and
`u'` be in `U⁰_c = S.classUnipotent₀ c`, the rational unipotent elements of level `S.M` for the
class `c` that fix the standard frame. Let `p = (c', γ)` and `p' = (c'', γ')` be near terms for `c`
at the same position `t` (`IsNearCellRepresentativeWithBesselFactor`). If `u γ` and `u' γ'` have the same frame image
(`frameImage`), then `p = p'`. -/
lemma IsNearCellRepresentativeWithBesselFactor.eq_of_frameImage_eq [S.HasLevelAndSizeBounds]
    {t : S.reducedImage besselS} {p p' : S.Classes × S.G E}
    {u u' : S.G E} (hu : u ∈ S.classUnipotent₀ c) (hu' : u' ∈ S.classUnipotent₀ c)
    (hp : S.IsNearCellRepresentativeWithBesselFactor c t p)
    (hp' : S.IsNearCellRepresentativeWithBesselFactor c t p')
    (h_frame : frameImage (u * p.2).val.val = frameImage (u' * p'.2).val.val) :
    p = p' := by
  obtain ⟨⟨⟨-, hp_rep⟩, -⟩, s, hs, rfl⟩ := hp
  obtain ⟨⟨⟨-, hp'_rep⟩, -⟩, s', hs', h_label⟩ := hp'
  have h_one {w : S.G E} (hw : w ∈ S.classUnipotent₀ c) : w ∈ S.termsOver c 1 c := hw.1.2
  have h_over : u * p.2 ∈ S.termsOver c s p.1 := by simpa using termsOver.mul (h_one hu) hs
  have h_over' : u' * p'.2 ∈ S.termsOver c s' p'.1 := by simpa using termsOver.mul (h_one hu') hs'
  -- Equal frames put `s` and `s'` in one coset; their labels are equal too, so `s' = s`.
  obtain rfl : s' = s := by
    have h_coset : s'⁻¹ * s ∈ S.reducedImage besselS :=
      termsOver.inv_mul_mem_reducedImage h_over' h_over h_frame.symm
    exact Subgroup.groupEquivQuotientProdSubgroup.injective
      (Prod.ext (QuotientGroup.eq.2 h_coset) h_label)
  -- So the classes agree, and the two terms lie in one double coset, which both represent.
  obtain ⟨h_class, h_mem⟩ : p.1 = p'.1 ∧ (u * p.2)⁻¹ * (u' * p'.2) ∈ S.classUnipotent₀ p.1 :=
    termsOver.eq_and_mem_classUnipotent₀ h_over h_over' h_frame
  have h_coset : DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ p.1) p.2 =
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ p.1) p'.2 :=
    (DoubleCoset.eq ..).2
      ⟨u'⁻¹ * u, mul_mem (inv_mem hu') hu, (u * p.2)⁻¹ * (u' * p'.2), h_mem, by group⟩
  exact Prod.ext h_class (by rw [← hp_rep, h_coset, h_class, hp'_rep])

end PoincareMap.BesselSeriesData

end MiddleRelation
