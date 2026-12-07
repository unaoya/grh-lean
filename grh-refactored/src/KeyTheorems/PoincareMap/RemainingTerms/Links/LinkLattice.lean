module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.LinkLatticeDiscriminant
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# The lattice of a link

Let `γ` be a term of cell rank `j`, `Λ` the lattice of a class, `A` the span of `e₁, …, e_ϱ`,
`I = A ∩ γ A`, `z` the last vector of the frame, of norm `-N`, and `M = S.M` the level of the
congruence group. The vectors of `Λ` orthogonal to `A` and `γ A` give a lattice `L¹` in the link of
`γ`, and those whose `e_a`-coordinates are divisible by `M` give the lattice `L⁺_γ`. The lattice
`L¹` is realized as an orthogonal complement: adjoin two vectors `z'`, `z''` of norm `N` to the
unimodular lattice `(Λ ∩ I^⊥)/(Λ ∩ I)` (`PoincareMap.IsQuotientBasis`), and take the complement of the
isotropic lists `(e_a, z + z')` and `(γ e_a, γ z + z'')`, `a < j`.

Notions from other files:
* `linkMatrix γ` sends `t` to the middle coordinates of `t` and `γ⁻¹ t`; `link γ` is its image of
  the orthogonal complement of `A + γ A`.
* `HasCellRank j γ` says that `γ` has cell rank `j`: `HasNormOneCommonFrameTail j γ`, the leading
  `j`-minor of the products of the two frames is nonzero, and `S.termDisc γ ≠ 0` exactly when
  `j = ϱ + 1`.
* `leadingIsotropicRowsIndex j k` is the index, among the products of `Λ ∩ A` with the frame of `k`, of
  those from the `e_a`, `a < j`; `framePairSaturationIndex k` is the index of the lattice spanned by the
  `e_a` and `k e_a` in the integral vectors of their span.
* `isotropicFramePair γ` has the columns `e₁, …, e_ϱ` and their images under `γ`.
* `PoincareMap.BesselSeriesData.IsOrthogonalLift` (earlier file): vectors orthogonal to `A` and `γ A` over the
  columns of `(0 | v)`, whose first columns are a basis of `I`.

## Main definitions and results

* `PoincareMap.BesselSeriesData.exists_lifts_linkDiscSq_le`: the discriminant of `L¹`.
* `PoincareMap.BesselSeriesData.exists_hasLevelLifts_linkDiscSq_le`: the discriminant of `L⁺_γ`.

## Relation to the literature

Source: new. The discriminant of the lattice of a link, part of the Poincaré map estimate, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : BesselSeriesData E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

variable [Fintype τ]

/-! ### The discriminant of `L⁺_γ` -/

variable (c γ) in
/-- The columns of `m` lie in the lattice `L⁺_γ`: they have integral lifts
(`PoincareMap.BesselSeriesData.HasIntegralOrthogonalLinkLifts`) whose parts in the isotropic space `A` are divisible by the level
`M`. These are the lifts in `M (Λ ∩ A) ⊕ Λ⁺`, where `Λ` is the lattice of `c` and
`Λ⁺ = Λ ∩ (X₀ ⊕ E z)`, with `X₀ ⊕ E z` the middle space of the frame. -/
def HasLevelLifts (m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)) : Prop :=
  ∃ ρ : Type, ∃ (_ : Fintype ρ) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)),
    (isotropicFramePair γ)ᴴ * S.ratGram * t = 0 ∧
    IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w) ∧
    IsIntMatrix (Ô E) (S.ideleM⁻¹ • (S.classCoord c * finAdeleMatrix t * w).toRows₁) ∧
    finAdeleMatrix (linkMatrix γ * t) * w = m

section LevelLifts

variable {σ : Type} {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)}

omit [Fintype τ] in
/-- Columns in the lattice `L⁺_γ` (`HasLevelLifts`) have integral lifts. -/
lemma HasLevelLifts.hasIntegralOrthogonalLinkLifts (h_lift : HasLevelLifts c γ m) :
    HasIntegralOrthogonalLinkLifts c γ m := by
  obtain ⟨ρ, _, t, w, h_orth, h_int, -, h_eq⟩ := h_lift
  exact ⟨ρ, _, t, w, h_orth, h_int, h_eq⟩

/-- If the columns of `m` lie in the lattice `L⁺_γ` (`HasLevelLifts`), so do those of `m V` for
every integral `V`. -/
lemma HasLevelLifts.mul (h_lift : HasLevelLifts c γ m) {V : Matrix τ σ (𝔸f E)}
    (hV : IsIntMatrix (Ô E) V) : HasLevelLifts c γ (m * V) := by
  classical
  obtain ⟨ρ, _, t, w, h_orth, h_int, h_level, rfl⟩ := h_lift
  refine ⟨ρ, inferInstance, t, w * V, h_orth, ?_, ?_, (Matrix.mul_assoc ..).symm⟩
  · rw [← Matrix.mul_assoc]
    exact h_int.mul hV
  · have h_assoc : S.ideleM⁻¹ • (S.classCoord c * finAdeleMatrix t * (w * V)).toRows₁ =
        S.ideleM⁻¹ • (S.classCoord c * finAdeleMatrix t * w).toRows₁ * V := by
      rw [← Matrix.mul_assoc, Matrix.smul_mul]
      rfl
    rw [h_assoc]
    exact h_level.mul hV

omit [Fintype τ] in
/-- If the columns of `m` lie in the lattice `L⁺_γ` (`HasLevelLifts`), then so do the columns of
`m.submatrix id e`, the columns of `m` chosen by `e`. -/
lemma HasLevelLifts.submatrix (h_lift : HasLevelLifts c γ m) (e : σ → τ) :
    HasLevelLifts c γ (m.submatrix id e) := by
  obtain ⟨ρ, _, t, w, h_orth, h_int, h_level, rfl⟩ := h_lift
  refine ⟨ρ, inferInstance, t, w.submatrix id e, h_orth, ?_, ?_, rfl⟩
  · exact fun a b ↦ h_int a (e b)
  · exact fun a b ↦ h_level a (e b)

end LevelLifts

variable [DecidableEq τ]

section Index

variable {n l : Type} {M N K : Submodule (Ô E) (n → 𝔸f E)}

/-- Let `g = S.ideleM` be the level as a unit of the finite adeles `𝔸f E`, and let `L' ≤ L` be
submodules of `n → 𝔸f E` over the ring `Ô E` of integral finite adeles. If `L'` has finite index in
`L` (`submoduleIndex L' L ≠ 0`, an infinite index being `0`), then `[L : g L] = [L' : g L']`. -/
lemma submoduleIndex_ideleM_smul_eq {L L' : Submodule (Ô E) (n → 𝔸f E)}
    (h_index : submoduleIndex L' L ≠ 0) (h_le : L' ≤ L) :
    submoduleIndex (S.ideleM • L) L = submoduleIndex (S.ideleM • L') L' := by
  -- Both sides times `[L : L']` equal `[L : g L']` (`g = S.ideleM`), via `g L' ≤ g L ≤ L` and via
  -- `g L' ≤ L' ≤ L`.
  have h_smul_le (K : Submodule (Ô E) (n → 𝔸f E)) : S.ideleM • K ≤ K :=
    Submodule.smul_le_self_of_tower (⟨_, S.ideleM_mem⟩ : Ô E) K
  have h_scale : submoduleIndex (S.ideleM • L') (S.ideleM • L) = submoduleIndex L' L :=
    AddSubgroup.relIndex_pointwise_smul S.ideleM L'.toAddSubgroup L.toAddSubgroup
  refine mul_right_cancel₀ h_index ?_
  calc
    submoduleIndex (S.ideleM • L) L * submoduleIndex L' L =
        submoduleIndex (S.ideleM • L') (S.ideleM • L) * submoduleIndex (S.ideleM • L) L := by
      rw [h_scale, mul_comm]
    _ = submoduleIndex (S.ideleM • L') L :=
      AddSubgroup.relIndex_mul_relIndex _ _ _ (Set.smul_set_mono h_le) (h_smul_le L)
    _ = submoduleIndex (S.ideleM • L') L' * submoduleIndex L' L :=
      (AddSubgroup.relIndex_mul_relIndex _ _ _ (h_smul_le L') h_le).symm

/-- The index of `N ⊓ K` in `M` is that of `K` in `M ⊓ N` times that of `N` in `M`. -/
lemma submoduleIndex_inf (M N K : Submodule (Ô E) (n → 𝔸f E)) :
    submoduleIndex (N ⊓ K) M = submoduleIndex K (M ⊓ N) * submoduleIndex N M := by
  rw [inf_comm N, inf_comm M]
  exact (AddSubgroup.relIndex_inf_mul_relIndex K.toAddSubgroup N.toAddSubgroup M.toAddSubgroup).symm

/-- If `M ≤ N`, then `N ⊓ K` and `K` have the same index in `M`. -/
lemma submoduleIndex_inf_of_le (h_le : M ≤ N) : submoduleIndex (N ⊓ K) M = submoduleIndex K M := by
  have h_one : submoduleIndex N M = 1 := AddSubgroup.relIndex_eq_one.2 h_le
  rw [submoduleIndex_inf, h_one, mul_one, inf_of_le_left h_le]

/-- If `M ≤ N`, the index in `M` of the elements of `N` that `f` maps into `L` is the index of `L`
in the image `f M`. -/
lemma submoduleIndex_inf_comap {L : Submodule (Ô E) (l → 𝔸f E)}
    (f : (n → 𝔸f E) →ₗ[Ô E] l → 𝔸f E) (h_le : M ≤ N) :
    submoduleIndex (N ⊓ L.comap f) M = submoduleIndex L (M.map f) := by
  rw [submoduleIndex_inf_of_le h_le]
  exact AddSubgroup.relIndex_comap L.toAddSubgroup f.toAddMonoidHom M.toAddSubgroup

end Index

/-- Let `γ` be a term of cell rank `j` from `c'` to `c`, and put
`k = S.translateByClassReps c c' γ`. Column `a` of `P` holds the products of `e_a` with the frame
`k e₁, …, k e_ϱ, k z`. The lattice `L` spanned by the columns is a copy of `(Λ ∩ A)/(Λ ∩ I)`, for
`Λ` the lattice of `c`, `A` the span of the `e_a` and `I = A ∩ γ A`. The index of `M L` in `L`
divides `M ^ (2 i f)`, where `M = S.M` is the level (`S.ideleM` as a finite idele), `i = min ϱ j`
and `f` is the number of infinite places. -/
lemma submoduleIndex_ideleM_smul_isotropicRows_dvd [HasPrimitiveRoot5040 E]
    {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    let P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
      (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ
    submoduleIndex (S.ideleM • colLattice (Ô E) P) (colLattice (Ô E) P) ∣
      S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by
  -- The span `Lⱼ` of the columns `a < j` has finite index in `L` and at most `i` generators.
  let Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
    (S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)
  let L : Submodule (Ô E) (Fin (𝔰.ϱ + 1) → 𝔸f E) := colLattice (Ô E) (isotropicRows Z)ᴴ
  let Zⱼ : Matrix (Fin (𝔰.ϱ + 1)) (IsotropicIndexBelow j) (𝔸f E) :=
    (Z.submatrix (fun a : IsotropicIndexBelow j ↦ a.1.castSucc) id)ᴴ
  let Lⱼ : Submodule (Ô E) (Fin (𝔰.ϱ + 1) → 𝔸f E) := colLattice (Ô E) Zⱼ
  have h_le : Lⱼ ≤ L := colLattice_le fun a ↦ col_mem_colLattice a.1
  have h_finite : submoduleIndex Lⱼ L ≠ 0 := (leadingIsotropicRowsIndex_pos hγ hj).ne'
  have h_level : submoduleIndex (S.ideleM • intVectors (Ô E) (IsotropicIndexBelow j))
      (intVectors (Ô E) (IsotropicIndexBelow j)) = S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by
    rw [← Nat.cast_inj (R := ℝ), submoduleIndex_smul_intVectors S.ideleM_mem, S.ideleM_val,
      genIndex_natCast, Fintype.card_subtype, Fin.card_filter_val_lt]
    push_cast
    ring
  have h_image : S.ideleM • intVectors (Ô E) (IsotropicIndexBelow j) ≤
      (S.ideleM • Lⱼ).comap (Zⱼ.mulVecLin.restrictScalars (Ô E)) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Zⱼ *ᵥ v, ⟨v, hv, rfl⟩, by simp⟩
  calc
    submoduleIndex (S.ideleM • L) L = submoduleIndex (S.ideleM • Lⱼ) Lⱼ :=
      submoduleIndex_ideleM_smul_eq h_finite h_le
    _ ∣ submoduleIndex (S.ideleM • intVectors (Ô E) (IsotropicIndexBelow j))
        (intVectors (Ô E) (IsotropicIndexBelow j)) := submoduleIndex_dvd_of_le _ h_image le_sup_left
    _ = S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := h_level

omit [DecidableEq τ] [Fintype τ] in
/-- Let `A` be the span of `e₁, …, e_ϱ` and let `γ` have cell rank `j` (`S.HasCellRank j γ`). Let
`u` be an orthogonal lift of `v`. An adelic vector of `A` is a combination of the rational basis of
`I = A ∩ γ A` formed by the columns of `u.toCols₁` if its products with the rows `isotropicRows` of
`S.frameProducts γ` vanish. The columns of `ω`, in the coordinates of `A`, are such vectors. So `ω`
is `u.toCols₁.toRows₁` times its rows `b ≥ j`. -/
lemma IsOrthogonalLift.eq_mul_of_isotropicRows_mul_eq_zero {σ : Type}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u)
    (hj : S.HasCellRank j γ) {ω : Matrix (Fin 𝔰.ϱ) σ (𝔸f E)}
    (hω : (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * ω = 0) :
    ω = finAdeleMatrix u.toCols₁.toRows₁ * ω.submatrix (fun a : IsotropicIndexAtOrAbove j ↦ a.1) id := by
  -- The difference has no coordinates at the indices `≥ j`, and the leading minor is not `0`.
  classical
  set d : Matrix (Fin 𝔰.ϱ) σ (𝔸f E) :=
    ω - finAdeleMatrix u.toCols₁.toRows₁ * ω.submatrix (fun a : IsotropicIndexAtOrAbove j ↦ a.1) id with hd
  have h_above (a : Fin 𝔰.ϱ) (ha : ¬a.1 < j) (b : σ) : d a b = 0 := by
    have h_row (x : IsotropicIndexAtOrAbove j) : u (.inl a) (.inl x) = if ⟨a, ha⟩ = x then 1 else 0 :=
      (hu.apply_inl ⟨a, ha⟩).1 x
    rw [hd, Matrix.sub_apply, mul_apply]
    simp [h_row, apply_ite (algebraMap E (𝔸f E))]
  have h_orth : (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * d = 0 := by
    have h_shared :
        (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * finAdeleMatrix u.toCols₁.toRows₁ =
          0 := by
      rw [isotropicRows, Matrix.submatrix_map, ← finAdeleMatrix_conjTranspose, ← Matrix.map_mul,
        hu.conjTranspose_isotropicRows_mul_eq_zero]
      simp
    rw [hd, Matrix.mul_sub, hω, ← Matrix.mul_assoc, h_shared, Matrix.zero_mul, sub_zero]
  let Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j (S.frameProducts γ)
  have h_padded : (isotropicRows (finAdeleMatrix Y))ᴴ * d = 0 := by
    rw [← h_orth]
    refine Matrix.ext fun a b ↦ ?_
    rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x.1 < j
    · simp [Y, paddedLeadingRows, hx]
    · simp [h_above x hx]
  have h_left : (finAdeleMatrix Y⁻¹)ᴴ.submatrix castSucc id * (isotropicRows (finAdeleMatrix Y))ᴴ =
    1 := by
    have h_inv : (finAdeleMatrix Y⁻¹)ᴴ * (finAdeleMatrix Y)ᴴ = 1 := by
      rw [← conjTranspose_mul, ← Matrix.map_mul, hj.paddedLeadingRows_mul_inv]
      simp
    calc
      _ = ((finAdeleMatrix Y⁻¹)ᴴ * (finAdeleMatrix Y)ᴴ).submatrix castSucc castSucc := rfl
      _ = 1 := by rw [h_inv, submatrix_one _ (castSucc_injective _)]
  rw [← sub_eq_zero, ← hd, ← Matrix.one_mul d, ← h_left, Matrix.mul_assoc, h_padded,
    Matrix.mul_zero]

omit [Fintype τ] [DecidableEq τ] in
/-- Let `γ` have cell rank `j`, and let the columns of `t w`, adelic combinations of rational
vectors orthogonal to `A` and `γ A`, be integral in the lattice `Λ` of `c`. Suppose that the part in
`A` of each has the same products with the frame of `γ` as some vector of `M (Λ ∩ A)`. Then their
images in the link lie in `L⁺_γ`, the lattice of the images of vectors of `Λ` orthogonal to `A` and
`γ A` whose part in `A` is divisible by `M` (`HasLevelLifts`): adding vectors of `I = A ∩ γ A` makes
the parts in `A` divisible by `M`. -/
lemma hasLevelLifts_of_col_mem (hj : S.HasCellRank j γ) {ρ : Type} [Fintype ρ]
    {t : Matrix 𝔰.BesselIndex ρ E} {w : Matrix ρ τ (𝔸f E)}
    (h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0)
    (h_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w))
    (h_mem : ∀ b : τ, (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ *ᵥ
        (S.classCoord c * finAdeleMatrix t * w).toRows₁.col b ∈
      S.ideleM • colLattice (Ô E) (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ) :
    HasLevelLifts c γ (finAdeleMatrix (linkMatrix γ * t) * w) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j ⊕ 𝔰.MiddleIndex) E,
      IsOrthogonalLift j γ (linkBasisMatrixOfStandardSource γ) u :=
    exists_orthogonal_lift hj (linkBasisMatrixOfStandardSource_spec γ).2
  set n : Matrix 𝔰.BesselIndex τ (𝔸f E) := S.classCoord c * finAdeleMatrix t * w with hn
  set P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
    (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ
  have h_exists (b : τ) : ∃ ω ∈ intVectors (Ô E) (Fin 𝔰.ϱ),
      P *ᵥ n.toRows₁.col b = S.ideleM • (P *ᵥ ω) := by
    obtain ⟨_, ⟨ω, hω, rfl⟩, h_products⟩ := h_mem b
    exact ⟨ω, hω, h_products.symm⟩
  choose ω hω h_products using h_exists
  -- `ι`, the part in `A` minus `M ω`, is orthogonal to the frame of `γ`, so it lies in `I`.
  let ι : Matrix (Fin 𝔰.ϱ) τ (𝔸f E) := n.toRows₁ - S.ideleM • (of ω)ᵀ
  have hι : ι = finAdeleMatrix u.toCols₁.toRows₁ * ι.submatrix (fun a : IsotropicIndexAtOrAbove j ↦ a.1)
    id := by
    refine hu.eq_mul_of_isotropicRows_mul_eq_zero hj (ext_col fun b ↦ ?_)
    change P *ᵥ (n.toRows₁.col b - S.ideleM • ω b) = 0
    rw [mulVec_sub, h_products b, mulVec_smul, sub_self]
  have h_shared :
      S.classCoord c * finAdeleMatrix u.toCols₁ = fromRows (finAdeleMatrix u.toCols₁.toRows₁)
        0 := by
    rw [hu.toCols₁_eq_fromRows, classCoord_eq_fromBlocks]
    ext (a | a) b <;> simp [mul_apply, Matrix.one_apply]
  have h_new : S.classCoord c * finAdeleMatrix (fromCols t u.toCols₁) *
      fromRows w (-ι.submatrix (fun a : IsotropicIndexAtOrAbove j ↦ a.1) id) =
        fromRows (S.ideleM • (of ω)ᵀ) n.toRows₂ := by
    rw [finAdeleMatrix, fromCols_map, mul_fromCols, fromCols_mul_fromRows, h_shared, ← hn,
      fromRows_mul, Matrix.mul_neg, ← hι, Matrix.zero_mul]
    ext (a | a) b <;> simp [ι]
  have hω_int : IsIntMatrix (Ô E) (of ω)ᵀ := fun a b ↦ hω b a
  refine ⟨ρ ⊕ IsotropicIndexAtOrAbove j, inferInstance, fromCols t u.toCols₁,
    fromRows w (-ι.submatrix (fun a : IsotropicIndexAtOrAbove j ↦ a.1) id), ?_, ?_, ?_, ?_⟩
  · rw [mul_fromCols, h_orth, hu.orthogonal_toCols₁, fromCols_zero]
  · rw [h_new]
    rintro (a | a) b
    · exact hω_int.smul S.ideleM_mem a b
    · exact h_int (.inr a) b
  · rwa [h_new, toRows₁_fromRows, inv_smul_smul]
  · rw [mul_fromCols, hu.linkMatrix_mul_toCols₁, finAdeleMatrix, fromCols_map,
    fromCols_mul_fromRows]
    simp

variable [HasPrimitiveRoot5040 E]

/-- Let `γ` be a term of cell rank `j` from `c'` to `c`, put `k = S.translateByClassReps c c' γ`,
and let `m` have integral entries. Column `a` of `P` holds the products of `e_a` with the frame
`k e₁, …, k e_ϱ, k z`; let `L` be the lattice spanned by the columns. Then some invertible integral
`B` has `P m x ∈ M L` for each of its columns `x`, and `genIndex (det B)`, the index of its lattice
in the integral vectors, is at most `M ^ (2 i f)`. Here `M = S.M` is the level, `i = min ϱ j` and
`f` is the number of infinite places. -/
lemma exists_basis_mulVec_mem_ideleM_smul {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) {m : Matrix (Fin 𝔰.ϱ) τ (𝔸f E)} (hm : IsIntMatrix (Ô E) m) :
    let P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
      (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ
    ∃ B : GL τ (𝔸f E), IsIntMatrix (Ô E) B.val ∧
      (∀ b : τ, P *ᵥ (m *ᵥ B.val.col b) ∈ S.ideleM • colLattice (Ô E) P) ∧
      genIndex B.val.det ≤ S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by
  intro P
  let F : (τ → 𝔸f E) →ₗ[Ô E] Fin (𝔰.ϱ + 1) → 𝔸f E := (P * m).mulVecLin.restrictScalars (Ô E)
  let K : Submodule (Ô E) (τ → 𝔸f E) :=
    intVectors (Ô E) τ ⊓ (S.ideleM • colLattice (Ô E) P).comap F
  have h_image : (intVectors (Ô E) τ).map F ≤ colLattice (Ô E) P := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨m *ᵥ x, hm.mulVec hx, mulVec_mulVec x P m⟩
  have h_dvd : submoduleIndex K (intVectors (Ô E) τ) ∣ S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) :=
    calc
      submoduleIndex K (intVectors (Ô E) τ) =
          submoduleIndex (S.ideleM • colLattice (Ô E) P) ((intVectors (Ô E) τ).map F) :=
        submoduleIndex_inf_comap F le_rfl
      _ ∣ submoduleIndex (S.ideleM • colLattice (Ô E) P) (colLattice (Ô E) P) :=
        submoduleIndex_dvd_of_le .id le_rfl
          (le_sup_of_le_left (h_image.trans_eq (Submodule.map_id _).symm))
      _ ∣ S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) :=
        submoduleIndex_ideleM_smul_isotropicRows_dvd hγ hj
  have hM : S.M ≠ 0 := by simp [Nat.Prime.ne_zero]
  obtain ⟨h_index_ne, h_index_le⟩ := ne_zero_and_le_of_dvd (pow_ne_zero _ hM) h_dvd
  let B := finiteIndexBasis (M := K) inf_le_left h_index_ne
  have hB : colLattice (Ô E) B.val = K :=
    colLattice_finiteIndexBasis (M := K) inf_le_left h_index_ne
  have hB_mem (b : τ) : B.val.col b ∈ K := hB.le (col_mem_colLattice b)
  have hB_int : IsIntMatrix (Ô E) B.val := fun a b ↦ (mem_inf.1 (hB_mem b)).1 a
  refine ⟨B, hB_int, fun b ↦ ?_, ?_⟩
  · rw [mulVec_mulVec]
    exact (mem_inf.1 (hB_mem b)).2
  · rw [← submoduleIndex_colLattice_intVectors hB_int, hB]
    exact_mod_cast h_index_le

/-- **The lattice of a link.** Let `E` be a CM field with a primitive root of unity of order `5040`,
and let `S : BesselSeriesData E 𝔰` be data of the filling theorem. Let `γ` be a term from `c'` to `c` of cell
rank `j`, and let the columns of `v` be a basis of its link. For some invertible finite-adelic `e`
the columns of `v e` lie in the lattice `L⁺_γ`, and the torsion index `S.framePairSaturationIndex` times the
discriminant of their lattice is at most `M ^ (2 i f) 𝗀♯ / N ^ f`. Here `M = S.M` is the level,
`N = S.N` is minus the norm of the last frame vector, `i = min ϱ j`, `f` is the number of infinite
places and `𝗀♯ = S.indexNormalizedBorderedMinorNorm j c c' γ` is `Nm (S.leadingAndLastMinor j γ) / N ^ f` divided by the two
indices `leadingIsotropicRowsIndex` at `S.translateByClassReps c c' γ` and at its inverse. -/
theorem exists_hasLevelLifts_linkDiscSq_le {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hv : HasLeftInv v)
    (hL : colSpan v = link γ) :
    ∃ e : GL τ (𝔸f E), HasLevelLifts c γ (finAdeleMatrix v * e.val) ∧
      S.framePairSaturationIndex (S.translateByClassReps c c' γ) ^ 2 * S.linkDiscSq v e ≤
        (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.indexNormalizedBorderedMinorNorm j c c' γ /
          S.N ^ numInfPlaces E) ^ 2 := by
  -- Start from the lattice `v e` with integral lifts `t w`, whose part in `A` is `m`. The vectors
  -- `x` for which `m x` is divisible by `M` modulo `A ∩ γ A` have a basis `B` of index at most
  -- `M ^ (2 i f)`, so the lattice of `v e B` is the one sought.
  obtain ⟨e, ⟨ρ, _, t, w, h_orth, h_int, h_eq⟩, h_disc, h_ne⟩ :=
    exists_lifts_linkDiscSq_le hγ hj hv hL
  let m : Matrix (Fin 𝔰.ϱ) τ (𝔸f E) := (S.classCoord c * finAdeleMatrix t * w).toRows₁
  have hm : IsIntMatrix (Ô E) m := fun a b ↦ h_int (.inl a) b
  obtain ⟨B, hB_int, hB_mem, hB_det⟩ := exists_basis_mulVec_mem_ideleM_smul hγ hj hm
  refine ⟨e * B, ?_, ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, ← h_eq, Matrix.mul_assoc]
    refine hasLevelLifts_of_col_mem (c := c) hj h_orth ?_ fun b ↦ ?_
    · rw [← Matrix.mul_assoc]
      exact h_int.mul hB_int
    · rw [← Matrix.mul_assoc, ← frameGram_translateByClassReps (c := c) (c' := c')]
      exact hB_mem b
  · have h_mul : S.linkDiscSq v (e * B) = S.linkDiscSq v e * genIndex B.val.det ^ 2 := by
      simp [linkDiscSq, mul_pow, mul_assoc]
    have h_nonneg : 0 ≤ S.linkDiscSq v e := by
      rw [linkDiscSq]
      positivity
    have h_det : 0 < genIndex B.val.det := genIndex_pos B.det
    have hN : (S.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
    set i₁ : ℝ := (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) : ℝ)
    set i₂ : ℝ := (S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ : ℝ)
    set i₃ : ℝ := (S.framePairSaturationIndex (S.translateByClassReps c c' γ) : ℝ)
    set G : ℝ := (S.M : ℝ) ^ (2 * min 𝔰.ϱ j * numInfPlaces E)
    have h_indices : i₁ * i₂ ≠ 0 := left_ne_zero_of_mul h_ne
    calc
      i₃ ^ 2 * S.linkDiscSq v (e * B)
        ≤ i₃ ^ 2 * (S.linkDiscSq v e * G ^ 2) := by grw [h_mul, hB_det]
      _ = G ^ 2 * (S.linkDiscSq v e * (i₁ * i₂ * i₃) ^ 2) / (i₁ * i₂) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 h_indices)]
        ring
      _ ≤ G ^ 2 * S.normalizedLeadingMinorNorm j γ ^ 2 / (i₁ * i₂) ^ 2 := by grw [h_disc]
      _ = (G * S.indexNormalizedBorderedMinorNorm j c c' γ / S.N ^ numInfPlaces E) ^ 2 := by
        have h_gauge : S.indexNormalizedBorderedMinorNorm j c c' γ =
            (S.N : ℝ) ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ / (i₁ * i₂) := hj.indexNormalizedBorderedMinorNorm_eq c c'
        rw [h_gauge]
        field_simp

end PoincareMap.BesselSeriesData
