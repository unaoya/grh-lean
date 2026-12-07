module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.SaturatedLinkLattices
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# The cut: from the lattice of a link to the vectors common to two links

Let `A` be the span of `e₁, …, e_ϱ`, `Λ` the lattice of a class and `M` the level. The vectors of
`Λ` orthogonal to `A` and `γ A` whose part in `A` is divisible by `M` give a lattice `L⁺_γ` in the
link of a term `γ`. We descend from it to its intersection with the link of a second term `γ'`,
and from there to the part orthogonal to `z⁺` and `Υ_γ⁻¹ z⁺`, which lies in
`L_γ = S.termLattice c c' γ`. The last step costs at most a principal minor of their Gram matrix.
So the discriminant of this part, times the torsion index `S.framePairSaturationIndex`, the discriminant of
the projection to the complement of the intersection and a gain `x` from the places where the
residue meets, is at most the gauge `S.congruenceScaledGauge` of the term (`nonempty_linkComplementLattice` below).

* `PoincareMap.BesselSeriesData.HasCellRank.abs_norm_minor_gram_linkVectors_mul_le`,
  `PoincareMap.BesselSeriesData.normalizedLeadingMinorNorm_sq_le_linkDiscSq_mul`: the cost of the cut, in the three cases of rank
  `0`, `1` and `2`. The first bounds the principal minors of the Gram matrix of the two vectors;
  the second is the resulting lower bound for the discriminant of a lattice in the link on whose
  span the `z`-forms are injective.
* `PoincareMap.BesselSeriesData.LinkComplementLattice`, `PoincareMap.BesselSeriesData.nonempty_linkComplementLattice`: the splitting of a link along
  its intersection with a second link.
* `PoincareMap.BesselSeriesData.HasIntegralOrthogonalLinkLifts.isIntMatrix_linkForm`: for two terms over one block, the form
  `S.linkForm / M` is integral on pairs of lifts.

Notions from other files:

* `PoincareMap.link γ`: the space of pairs (class of `y`, class of `γ⁻¹ y`) in `(A^⊥ / A)²`, with `y`
  orthogonal to `A` and `γ A`. Here `A^⊥ / A = X₀ ⊥ E z` with `z` of norm `-N`, and the link is
  the graph of an isometry `Υ_γ` of `X₀ ⊥ E z⁺`, with `z⁺` of norm `N`.
* `PoincareMap.BesselSeriesData.linkDiscSq`: for a rational basis `v` and an adelic change of basis `e`,
  `S.linkDiscSq v e` is the squared discriminant of the lattice `v e` for `S.positivePairGram`, which on
  the link is the form of `X₀ ⊥ E z⁺`.
* `PoincareMap.BesselSeriesData.HasIntegralOrthogonalLinkLifts`, `PoincareMap.BesselSeriesData.HasLevelLifts`: the columns of a matrix are the
  images in the link of vectors of `Λ` orthogonal to `A` and `γ A`, respectively lie in `L⁺_γ`.
* `PoincareMap.BesselSeriesData.termsOver`: `S.termsOver c s c'` is the block of rational `γ` whose matrix in the
  bases of the lattices of `c` and `c'` is integral with reduction `s`.

## Relation to the literature

Source: new. Part of the gain for pairs of terms in the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

open Matrix Submodule Module Finset Fin Fintype Pointwise

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {τ : Type}
  {S : BesselSeriesData E 𝔰}

variable (S) in
/-- A splitting of the link of `γ` along its intersection with the link of `γ'`, with a complement
of rank `i` and a lattice in it whose vectors have integral lifts modulo the intersection. The
discriminant of this lattice, times `x`, the torsion index of `γ` and the discriminant of
`S.leftTermLatticeInCommonLink`, the part of `L_γ` common to the two links, is at most the gauge
`𝗀* = S.congruenceScaledGauge j c c' γ`.
The name `LinkSplitting` referred to splitting the link along the intersection and its complement. -/
structure LinkComplementLattice (c c' : S.Classes) (j : Fin (𝔰.ϱ + 2)) (x : ℕ) (γ γ' : S.G E) (i : ℕ) where
  /-- The index set of a family that spans the intersection of the links. -/
  CommonIndex : Type
  /-- The finite indexing of the family spanning the intersection of the two links. -/
  [fintypeCommonIndex : Fintype CommonIndex]
  /-- A family that spans the intersection of the links. -/
  commonCols : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) CommonIndex E
  /-- A basis of a complement of the intersection in the link of `γ`. -/
  complCols : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E
  /-- The change of basis from `complCols` to the lattice basis in the complement.
  The name `complLattice` referred to the lattice with basis `complCols * complementBasisChange`. -/
  complementBasisChange : GL (Fin i) (𝔸f E)
  /-- The coefficients of the vectors of the intersection that are added to the basis vectors. -/
  complShear : Matrix CommonIndex (Fin i) (𝔸f E)
  /-- The columns of `commonCols` span the intersection of the links. -/
  colSpan_common : colSpan commonCols = link γ ⊓ link γ'
  /-- The complement lies in the link of `γ`. -/
  colSpan_compl_le : colSpan complCols ≤ link γ
  /-- The columns of `complCols` are independent modulo the intersection. -/
  eq_zero_of_mulVec_mem : ∀ t : Fin i → E, complCols *ᵥ t ∈ link γ ⊓ link γ' → t = 0
  /-- The intersection and the complement span the link of `γ`. -/
  colSpan_fromCols : colSpan (fromCols commonCols complCols) = link γ
  /-- The basis vectors, moved along the intersection by `complShear`, have integral lifts. -/
  hasIntegralOrthogonalLinkLifts :
    HasIntegralOrthogonalLinkLifts c γ
      (finAdeleMatrix commonCols * complShear + finAdeleMatrix complCols * complementBasisChange.val)
  /-- The part of `L_γ` common to the two links is a full lattice in `commonLinkX₀Projection γ γ'`. -/
  isLatticeOfRank_leftTermLatticeInCommonLink :
    IsLatticeOfRank (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ')
  /-- The bound by the gauge, squared. -/
  discriminant_sq_mul_le :
    (S.framePairSaturationIndex (S.translateByClassReps c c' γ) *
        discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') * x) ^ 2 *
      S.linkDiscSq complCols complementBasisChange ≤ S.congruenceScaledGauge j c c' γ ^ 2

section

omit [HasPrimitiveRoot5040 E]

/-- Let `γ` have cell rank `j ≤ ϱ + 1` (`S.HasCellRank`). The dimension of the intersection of the
links of `γ` and `γ'` exceeds that of `commonLinkX₀Projection γ γ'`, the vectors of `X₀` that both links send
to one vector of `X₀`, by at most `2`, and by at most `1` unless `j = ϱ + 1`. -/
lemma HasCellRank.finrank_link_inf_le {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h_cell : S.HasCellRank j γ) (γ' : S.G E) :
    finrank E ↥(link γ ⊓ link γ') ≤ finrank E (commonLinkX₀Projection γ γ') + (1 + (j - 𝔰.ϱ)) := by
  have h_linked : finrank E (preimageX₀UnderLinkIsometry γ) + (j - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_preimageX₀UnderLinkIsometry_add_sub
  have h_corank : finrank E (preimageX₀UnderLinkIsometry γ) + finrank E ↥(link γ ⊓ link γ') ≤
      finrank E (commonLinkX₀Projection γ γ') + (𝔰.k + 1) := finrank_preimageX₀UnderLinkIsometry_add_finrank_inf_le γ γ'
  omega

/-- Let `γ` have the top cell rank `j = ϱ + 1`, and let the links of `γ` and `γ'` be equal, that is,
of corank `S.linkCorank γ γ' = 0`. Then the dimension of their intersection exceeds by `2` that of
`commonLinkX₀Projection γ γ'`, the vectors of `X₀` that both links send to one vector of `X₀`. -/
lemma HasCellRank.finrank_link_inf_eq_add_two {γ γ' : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h_cell : S.HasCellRank j γ) (h_top : 𝔰.ϱ < j) (h_corank : S.linkCorank γ γ' = 0) :
    finrank E ↥(link γ ⊓ link γ') = finrank E (commonLinkX₀Projection γ γ') + 2 := by
  have hj : j - 𝔰.ϱ = 1 := by omega
  have h_linked : finrank E (preimageX₀UnderLinkIsometry γ) + (j - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_preimageX₀UnderLinkIsometry_add_sub
  have h_common : finrank E (commonLinkX₀Projection γ γ') ≤ finrank E (preimageX₀UnderLinkIsometry γ) :=
    finrank_mono ((commonLinkX₀Projection_le_preimageX₀UnderLinkIsometry_inf γ γ').trans inf_le_left)
  have h_le : finrank E ↥(link γ ⊓ link γ') ≤ finrank E (commonLinkX₀Projection γ γ') + (1 + (j - 𝔰.ϱ)) :=
    h_cell.finrank_link_inf_le γ'
  rw [linkCorank] at h_corank
  omega

end

-- Keeps definitional checks from unfolding the finite sums.
/-- **The splitting.** Let `γ` be a term of cell rank `j` over the classes `c`, `c'` with reduction
`s`, where `s` is compatible with the unipotent character (`S.Agrees s`). Let `x` be a natural
number that is at most the norm `S.frameIntersectionPlaceNormProd s` of the product of the places with `S.HasNonzeroFrameIntersectionAt s`, and
that is `1` unless `j = ϱ + 1` and the links of `γ` and `γ'` are equal. Then there is a
`LinkComplementLattice`, which consists of the following. Its `complCols` are a basis of a complement of the
intersection of the two links in the link of `γ`, of rank `S.linkCorank γ γ'`, the codimension of
the intersection. Its `complementBasisChange` is a lattice in the complement whose basis vectors have
integral lifts modulo the intersection. The part `S.leftTermLatticeInCommonLink c c' γ γ'` of the lattice `L_γ` of
the term that is common to the two links is a full lattice in `commonLinkX₀Projection γ γ'`. Finally
`(t * d * x) ^ 2 * D ≤ 𝗀* ^ 2`. Here `t` is the torsion index `S.framePairSaturationIndex` of the matrix of
`γ` in the bases of the lattices of `c` and `c'`, `d` is the discriminant of the common part, `D` is
the squared discriminant of the lattice in the complement, and the gauge
`𝗀* = S.congruenceScaledGauge j c c' γ` is a power of the congruence level `M` times `S.indexNormalizedBorderedMinorNorm j c c'
γ / (S.N ^ f * S.normalizedLeadingMinorNorm j γ)` times the larger of `S.termDiscNorm γ` and
`S.N ^ f * S.normalizedLeadingMinorNorm j γ`, with `f` the number of infinite places. -/
theorem nonempty_linkComplementLattice {c c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)} {s : S.ResidueGL}
    {x : ℕ} (hs : S.Agrees s) (h_term : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (γ' : S.G E) (hx : x ≤ S.frameIntersectionPlaceNormProd s)
    (h_top : x ≠ 1 → 𝔰.ϱ < j) (h_corank : x ≠ 1 → S.linkCorank γ γ' = 0) :
    Nonempty (S.LinkComplementLattice c c' j x γ γ' (S.linkCorank γ γ')) := by
  -- Take a basis of `link γ` in three orthogonal parts: `m` spans the kernel of the two `z`-forms
  -- in the intersection of the links, `m` and `u` span the intersection, and `y` completes them.
  -- The discriminant of the lattice of the link is the product of those of three graded pieces.
  let V := link γ ⊓ link γ' ⊓ (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker
  let t := finrank E V
  let m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin t) E := subspaceColumnBasis V
  have hm : HasLeftInv m := ⟨_, (subspaceColumnBasis_spec V).1⟩
  have hm_span : colSpan m =
      link γ ⊓ link γ' ⊓ (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker :=
    (subspaceColumnBasis_spec V).2
  have hm_link : colSpan m ≤ link γ := hm_span.trans_le (inf_le_left.trans inf_le_left)
  have hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0 :=
    mul_eq_zero_of_colSpan_le_ker (hm_span.trans_le inf_le_right)
  obtain ⟨r, u, hu⟩ : ∃ (r : ℕ) (u : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E),
      IsBasisExtensionByKernelColumns (mᴴ * S.positivePairGram) m (link γ ⊓ link γ') u :=
    exists_isBasisExtensionByKernelColumns (det_gram_positivePairGram_ne_zero hm) (hm_span.trans_le inf_le_left)
  have hmu_span : colSpan (fromCols m u) = link γ ⊓ link γ' := hu.colSpan_fromCols
  obtain ⟨i, y, hy⟩ : ∃ (i : ℕ) (y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E),
      IsBasisExtensionByKernelColumns ((fromCols m u)ᴴ * S.positivePairGram) (fromCols m u) (link γ) y :=
    exists_isBasisExtensionByKernelColumns (det_gram_positivePairGram_ne_zero hu.hasLeftInv)
      (hmu_span.trans_le inf_le_left)
  set k : S.GFin := S.translateByClassReps c c' γ
  obtain ⟨f, hf, hf_disc : S.framePairSaturationIndex k ^ 2 * S.linkDiscSq (fromCols (fromCols m u) y) f ≤
      (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.indexNormalizedBorderedMinorNorm j c c' γ /
        S.N ^ numInfPlaces E) ^ 2⟩ :=
    exists_hasLevelLifts_linkDiscSq_le h_term h_cell hy.hasLeftInv hy.colSpan_fromCols
  obtain ⟨a₁, v, z, ha₁, hv, h_split₂ : S.linkDiscSq (fromCols m u) a₁ * S.linkDiscSq y v =
      S.linkDiscSq (fromCols (fromCols m u) y) f⟩ := hf.exists_orthogonal_split hy.mul_eq_zero
  obtain ⟨a, v₀, z₀, ha, hv₀, h_split₁ : S.linkDiscSq m a * S.linkDiscSq u v₀ =
      S.linkDiscSq (fromCols m u) a₁⟩ := ha₁.exists_orthogonal_split hu.mul_eq_zero
  -- The part `m` is compared with `S.leftTermLatticeInCommonLink`.
  have h_common : colSpan m.toRows₁.toRows₁ = commonLinkX₀Projection γ γ' := by
    rw [commonLinkX₀Projection, ← hm_span, ← LinearMap.range_comp]
    rfl
  obtain ⟨h_rank₀, h_lattice, hm_disc⟩ : t = finrank E (commonLinkX₀Projection γ γ') ∧
      IsLatticeOfRank (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') ∧
      discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') ^ 2 ≤
        S.linkDiscSq m a := by
    rw [leftTermLatticeInCommonLink, ← h_common]
    exact ha.discriminant_sq_le hm hm_link hm_forms c'
  have h_rank₁ : finrank E (commonLinkX₀Projection γ γ') + r = finrank E ↥(link γ ⊓ link γ') := by
    simpa [← h_rank₀] using hu.card_add_eq_finrank
  have h_rank₂ : t + r + i = 𝔰.k + 1 := by simpa [finrank_link] using hy.card_add_eq_finrank
  obtain rfl : i = S.linkCorank γ γ' := by
    rw [linkCorank]
    omega
  -- The part `u` has rank `r ≤ 2`, and the two `z`-forms are injective on its span.
  have hr_le : r ≤ 1 + (j - 𝔰.ϱ) :=
    Nat.le_of_add_le_add_left (h_rank₁.trans_le (h_cell.finrank_link_inf_le γ'))
  have hr_eq (hx_ne : x ≠ 1) : r = 2 := Nat.add_left_cancel
    (h_rank₁.trans (h_cell.finrank_link_inf_eq_add_two (h_top hx_ne) (h_corank hx_ne)))
  have hu_inv : HasLeftInv (zRowBlockDiagonal (S.ratMiddle E) * u) := .of_ker_le_bot fun w hw ↦
    hu.eq_zero_of_mulVec_mem w (hm_span.ge ⟨hu.colSpan_le ⟨w, rfl⟩, by simpa using hw⟩)
  set G : ℝ := S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ
  have hu_forms : finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) *
      (finAdeleMatrix m * z₀ + finAdeleMatrix u * v₀.val) =
        finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E) * u) * v₀.val := by
    simp [← Matrix.mul_assoc, ← Matrix.map_mul, hm_forms, Matrix.mul_add]
  have hu_disc : x ^ 2 * S.normalizedLeadingMinorNorm j γ ^ 2 ≤ S.linkDiscSq u v₀ * G ^ 2 :=
    normalizedLeadingMinorNorm_sq_le_linkDiscSq_mul hs h_term h_cell hx hr_le hr_eq
      (hu.colSpan_le.trans inf_le_left) hu_inv v₀ hv₀.hasIntegralOrthogonalLinkLifts hu_forms
  refine ⟨{
    CommonIndex := Fin t ⊕ Fin r
    commonCols := fromCols m u
    complCols := y
    complementBasisChange := v
    complShear := z
    colSpan_common := hmu_span
    colSpan_compl_le := hy.colSpan_le
    eq_zero_of_mulVec_mem := fun w hw ↦ hy.eq_zero_of_mulVec_mem w (hmu_span.ge hw)
    colSpan_fromCols := hy.colSpan_fromCols
    hasIntegralOrthogonalLinkLifts := hv.hasIntegralOrthogonalLinkLifts
    isLatticeOfRank_leftTermLatticeInCommonLink := h_lattice
    discriminant_sq_mul_le := le_of_mul_le_mul_right ?_ (pow_pos h_cell.normalizedLeadingMinorNorm_pos 2) }⟩
  have hN : (S.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  calc (S.framePairSaturationIndex k *
          discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') * x) ^ 2 *
        S.linkDiscSq y v * S.normalizedLeadingMinorNorm j γ ^ 2
    _ = discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') ^ 2 *
        S.framePairSaturationIndex k ^ 2 * S.linkDiscSq y v * (x ^ 2 * S.normalizedLeadingMinorNorm j γ ^ 2) := by ring
    _ ≤ S.linkDiscSq m a * S.framePairSaturationIndex k ^ 2 * S.linkDiscSq y v *
        (S.linkDiscSq u v₀ * G ^ 2) := by
      have hm_nonneg : 0 ≤ S.linkDiscSq m a := (sq_nonneg _).trans hm_disc
      have hy_nonneg : 0 ≤ S.linkDiscSq y v := mul_nonneg (abs_nonneg _) (sq_nonneg _)
      gcongr
    _ = S.framePairSaturationIndex k ^ 2 * S.linkDiscSq ((m.fromCols u).fromCols y) f * G ^ 2 := by
      rw [← h_split₂, ← h_split₁]
      ring
    _ ≤ (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.indexNormalizedBorderedMinorNorm j c c' γ /
        S.N ^ numInfPlaces E) ^ 2 * G ^ 2 := by gcongr
    _ = S.congruenceScaledGauge j c c' γ ^ 2 * S.normalizedLeadingMinorNorm j γ ^ 2 := by
      simp only [congruenceScaledGauge, h_cell.maxMinorGaugeAndDiscNorm_eq, h_cell.indexNormalizedBorderedMinorNorm_eq, G]
      field_simp

omit [HasPrimitiveRoot5040 E] in
/-- Let `a w` and `b w'` be adelic combinations of the rational columns `a` and `b`. Their matrix
of products for the form `r B` is `wᴴ (r aᴴ B b) w'`, with `finAdeleMatrix` the diagonal embedding
of rational matrices into adelic ones. -/
lemma gram_finAdeleMatrix_mul {n σ τ ι κ : Type} [Fintype n] [Fintype σ] [Fintype τ] (r : E)
    (B : Matrix n n E) (a : Matrix n σ E) (b : Matrix n τ E) (w : Matrix σ ι (𝔸f E))
    (w' : Matrix τ κ (𝔸f E)) :
    (finAdeleMatrix a * w)ᴴ * finAdeleMatrix (r • B) * (finAdeleMatrix b * w') =
      wᴴ * (finAdeleMatrix (r • (aᴴ * B * b)) * w') := by
  simp [finAdeleMatrix_conjTranspose, Matrix.mul_assoc]

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` be terms over the classes `c`, `c'` with the same reduction `s` modulo the
level `M = S.M`. Let `w` and `w'` have integral lifts (`HasIntegralOrthogonalLinkLifts`): their columns are the
images, in the links of `γ` and `γ'`, of vectors of the lattice of `c`. Then the products of the
columns of `w` with those of `w'` for the form `S.linkForm / M` are integral adeles. Here
`S.linkForm = diag(T, -T)` on two copies of `X₀ ⊕ E z`, of Gram matrix `T`. -/
lemma HasIntegralOrthogonalLinkLifts.isIntMatrix_linkForm {c c' : S.Classes} {s : S.ResidueGL} {γ γ' : S.G E}
    {σ : Type} {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)}
    {w' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ (𝔸f E)} (h_lift : HasIntegralOrthogonalLinkLifts c γ w)
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s c')
    (h_lift' : HasIntegralOrthogonalLinkLifts c γ' w') :
    IsIntMatrix (Ô E) (wᴴ * finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) * w') := by
  -- The matrix `k` of `δ = γ γ'⁻¹` in the basis of the lattice is congruent to `1` modulo `M`. The
  -- pairing is `-nᴴ J (k - 1) n' / M` for the integral lifts `n`, `n'` of `w`, `w'` and the Gram
  -- matrix `J` of the lattice.
  classical
  obtain ⟨ρ, _, t, u, ht_orth, hn_int, rfl⟩ := h_lift
  obtain ⟨ρ', _, t', u', ht'_orth, hn'_int, rfl⟩ := h_lift'
  set n : Matrix 𝔰.BesselIndex τ (𝔸f E) := S.classCoord c * finAdeleMatrix t * u with hn
  set n' : Matrix 𝔰.BesselIndex σ (𝔸f E) := S.classCoord c * finAdeleMatrix t' * u' with hn'
  let δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ * γ'⁻¹ : S.G E)
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c (γ * γ'⁻¹)
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram
  have hJ_int : IsIntMatrix (Ô E) J := S.isUnimodular_latticeMiddle.splitGram.isIntMatrix
  have hk_congr : IsIntMatrix (Ô E) (S.ideleM⁻¹ • (k - 1)) := by
    have h_one : γ * γ'⁻¹ ∈ S.termsOver c 1 c := by simpa using termsOver.mul hγ (.inv hγ')
    have h_level : S.translateByClassReps c c (γ * γ'⁻¹) ∈ unitaryLevel (Ô E) S.ideleM J :=
      S.principalLevel_eq_unitaryLevel.le h_one
    exact h_level.right
  -- The pairing of the rational vectors, over `E`.
  have h_rat : (linkMatrix γ * t)ᴴ * ((S.M⁻¹ : E) • S.linkForm) * (linkMatrix γ' * t') =
      (S.M⁻¹ : E) • (tᴴ * S.ratGram * t') - (S.M⁻¹ : E) • (tᴴ * S.ratGram * (δ * t')) := by
    simpa [δ, fromBlocks_smul] using gram_linkMatrix_mul ht_orth ht'_orth (S.M⁻¹ : E) (S.M⁻¹ : E)
  -- `S.classCoord c` carries `S.ratGram` to `J` and conjugates `δ` to `k`.
  have h_gram (y : Matrix 𝔰.BesselIndex ρ' E) :
      uᴴ * finAdeleMatrix (tᴴ * S.ratGram * y) * u' =
        nᴴ * J * (S.classCoord c * finAdeleMatrix y * u') := by
    rw [← classCoord_gram c, hn]
    simp only [J, conjTranspose_mul, Matrix.mul_assoc]
  have h_conj : S.classCoord c * finAdeleMatrix δ = k * S.classCoord c := by
    have hk_eq : k = S.classCoord c * finAdeleMatrix δ * (classBasis c).val :=
      congrArg Units.val (coe_translateByClassReps c c (γ * γ'⁻¹))
    rw [hk_eq, classCoord, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have h_move : S.classCoord c * finAdeleMatrix (δ * t') * u' = k * n' := by
    rw [finAdeleMatrix, Matrix.map_mul, ← Matrix.mul_assoc, h_conj, hn']
    simp only [Matrix.mul_assoc]
  have hM_inv : ((S.M⁻¹ : E) : 𝔸f E) = S.ideleM⁻¹.val := by simp [ideleM]
  have h_pairing :
      (finAdeleMatrix (linkMatrix γ * t) * u)ᴴ * finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) *
          (finAdeleMatrix (linkMatrix γ' * t') * u') =
        -(nᴴ * J * (S.ideleM⁻¹ • (k - 1) * n')) :=
    calc (finAdeleMatrix (linkMatrix γ * t) * u)ᴴ * finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) *
          (finAdeleMatrix (linkMatrix γ' * t') * u')
      _ = uᴴ * finAdeleMatrix
          ((linkMatrix γ * t)ᴴ * ((S.M⁻¹ : E) • S.linkForm) * (linkMatrix γ' * t')) * u' := by
        simpa only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul] using
          gram_finAdeleMatrix_mul (S.M⁻¹ : E) S.linkForm (linkMatrix γ * t)
            (linkMatrix γ' * t') u u'
      _ = S.ideleM⁻¹.val • (uᴴ * finAdeleMatrix (tᴴ * S.ratGram * t') * u') -
          S.ideleM⁻¹.val • (uᴴ * finAdeleMatrix (tᴴ * S.ratGram * (δ * t')) * u') := by
        rw [h_rat, ← hM_inv]
        simp [Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul]
      _ = S.ideleM⁻¹.val • (nᴴ * J * n') - S.ideleM⁻¹.val • (nᴴ * J * (k * n')) := by
        rw [h_gram t', h_gram (δ * t'), h_move]
      _ = -(nᴴ * J * (S.ideleM⁻¹ • (k - 1) * n')) := by
        simp [Units.smul_def, smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [h_pairing]
  exact ((hn_int.conjTranspose.mul hJ_int).mul (hk_congr.mul hn'_int)).neg

end PoincareMap.BesselSeriesData
