module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.CongruenceLinkLifts
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Saturated lattices in the definite part of a link

In the kernel of the two last frame forms, the Gram matrix is the one on
the definite block. Compare the induced lattice with its saturation in
that block via the index of the products with the moved frame.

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

section

variable {c c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

variable [Fintype τ] {s : S.ResidueGL} {x : ℕ}

omit [HasPrimitiveRoot5040 E] in
/-- Let `V` be a subspace of `X₀` and let `Λ` be the lattice of the class `c`. Let the frame be
`e₁, …, e_ϱ, z`, with isotropic part `A` spanned by `e₁, …, e_ϱ`, and let
`k = S.translateByClassReps c c' γ`. The index of `Λ ∩ V ∩ L_γ` in the saturated lattice `Λ ∩ V`
(`saturatedLattice`) is read on the products with the image of the frame under `k`. It is the index,
in the module of the products of vectors of `Λ ∩ V` with this image, of those products that are `M`
times the products of a vector of `Λ ∩ A`. -/
lemma submoduleIndex_termLattice (V : Submodule E (𝔰.κ → E)) :
    submoduleIndex (S.termLattice c c' γ) (saturatedLattice (S.gram_classCoordX₀ c) V) =
      mappedLatticeIntersectionIndex (S.gram_classCoordX₀ c) V
        ((movedFrameMiddleCoords (S.translateByClassReps c c' γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ
          *
          S.latticeMiddle (𝔸f E))
        (S.ideleM • colLattice (Ô E)
          (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
            (S.translateByClassReps c c' γ)))ᴴ) := by
  rw [termLattice, classLatticeX₀, submoduleIndex_inf_comap _ (saturatedLattice_le _ V),
    mappedLatticeIntersectionIndex, saturatedLattice, colLattice, colLattice, colLattice, ← Submodule.map_comp,
    ← Matrix.mul_assoc _ (S.classCoordX₀ c), mulVecLin_mul _ (sublatticeBasis _ V)]
  rfl

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `m` be pairs of vectors of `X₀ ⊕ E z` on which both `z`-forms, the products
with `z` on the two halves, vanish. Then the first half of any adelic combination `m a` of them
lies in `X₀`: its `z`-coordinate is zero. -/
lemma toRows₁_mul_eq_fromRows_zero {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0) (a : Matrix τ τ (𝔸f E)) :
    (finAdeleMatrix m * a).toRows₁ = fromRows (finAdeleMatrix m.toRows₁.toRows₁ * a) 0 := by
  simp_all [← ext_iff, mul_apply, middleGram, Nat.Prime.ne_zero]

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `m` lie in the link of `γ`, and let both `z`-forms vanish on them. Their Gram
matrix for `S.positivePairGram` is the standard Gram matrix of their parts in `X₀`. -/
lemma gram_positivePairGram_eq_gram_toRows₁ {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hm_link : colSpan m ≤ link γ) (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0) :
    mᴴ * S.positivePairGram * m = m.toRows₁.toRows₁ᴴ * m.toRows₁.toRows₁ := by
  -- The two halves of `m` have equal Gram matrices and no `z`-coordinates, and `S.positivePairGram` is
  -- the mean of the forms on the two halves where the `z`-forms vanish.
  classical
  have h_isotropic : mᴴ * S.linkForm * m = 0 := gram_linkForm_eq_zero_of_le_link hm_link hm_link
  simp_all [← ext_iff, positivePairGram, mul_apply, middleGram, add_neg_eq_zero, ← two_mul,
    Nat.Prime.ne_zero, Matrix.one_apply, Matrix.mul_add, Matrix.add_mul]

end

/-- **The part in `X₀`.** Let `m` have a left inverse. Let its columns span a subspace of `link γ`
on which both `z`-forms vanish: `zRowBlockDiagonal (S.ratMiddle E) * m = 0`, the rows indexed by `z`
in each copy. Let `p = m.toRows₁.toRows₁` be the parts in `X₀`. Let the lattice with basis `m a` lie
in `L⁺_γ` (`HasLevelLifts`): it has integral lifts whose part in `A` is divisible by the level `M`.
Let `V` be the span of the columns of `p`. Let `L` be the intersection of `saturatedLattice` of `V`
with `L_γ = S.termLattice c c' γ`. Then `r = finrank E V`, and `L` is a lattice of rank `r`. Its
squared discriminant is at most `S.linkDiscSq m a`, the squared discriminant of `m a`, as `L`
contains the columns of `p a`. -/
lemma HasLevelLifts.discriminant_sq_le {c : S.Classes} {γ : S.G E} {r : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E} (hm : HasLeftInv m)
    (hm_link : colSpan m ≤ link γ) (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0)
    {a : GL (Fin r) (𝔸f E)} (h_lift : HasLevelLifts c γ (finAdeleMatrix m * a.val))
    (c' : S.Classes) :
    let V : Submodule E (𝔰.κ → E) := colSpan m.toRows₁.toRows₁
    let L : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
      saturatedLattice (S.gram_classCoordX₀ c) V ⊓ S.termLattice c c' γ
    r = finrank E V ∧
      IsLatticeOfRank (finrank E V) L ∧
      discriminant (finrank E V) L ^ 2 ≤ S.linkDiscSq m a := by
  -- The integral lifts `n` of `m a` show that the columns of `p a` lie in `L`. So `L` has finite
  -- index in the saturated lattice of `V`, and its discriminant is at most that of `p a`.
  intro V L
  let p : Matrix 𝔰.κ (Fin r) E := m.toRows₁.toRows₁
  have h_gram : mᴴ * S.positivePairGram * m = pᴴ * p := gram_positivePairGram_eq_gram_toRows₁ hm_link hm_forms
  have h_det : (pᴴ * p).det ≠ 0 := by
    rw [← h_gram]
    exact det_gram_positivePairGram_ne_zero hm
  have hp_inv : HasLeftInv p := ⟨(pᴴ * p)⁻¹ * pᴴ, by simp [h_det, Matrix.mul_assoc]⟩
  have h_rank : r = finrank E V := by simpa using card_eq_finrank_colSpan hp_inv
  have h_disc : S.linkDiscSq m a =
      genIndex (finAdeleMatrix (pᴴ * p)).det * genIndex a.val.det ^ 2 := by
    simp [← genIndex_algebraMap, RingHom.map_det, linkDiscSq, h_gram]
  obtain ⟨ρ, _, t, w, h_orth, hn_int, hn_level, h_eq⟩ := h_lift
  set n : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E) := S.classCoord c * finAdeleMatrix t * w
  let k : S.GFin := S.translateByClassReps c c' γ
  let T : 𝔰.Form (𝔸f E) := S.latticeMiddle (𝔸f E)
  have hn_z : zRowBlockDiagonal T * linkMatrix k * n =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * (finAdeleMatrix m * a.val) := by
    rw [← h_eq]
    exact zRowBlockDiagonal_mul_linkMatrix_mul_classCoord c c' γ t w
  have hn_orth : (isotropicFramePair k)ᴴ * T.splitGram * n = 0 :=
    isotropicFramePair_mul_classCoord_eq_zero c c' h_orth w
  let Y : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.MiddleIndex (𝔸f E) :=
    (movedFrameMiddleCoords (k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ * T
  have h_middle : n.toRows₂.toRows₁ = S.classCoordX₀ c * (finAdeleMatrix p * a.val) := by
    apply toRows_classCoord_mul (γ := γ)
    rw [h_eq]
    exact toRows₁_mul_eq_fromRows_zero hm_forms a.val
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * (finAdeleMatrix p * a.val)) := by
    rw [← h_middle]
    exact fun i ↦ hn_int (.inr (.inl i))
  -- `n` is orthogonal to both frames, so the products of its middle part with the frame of `γ` are
  -- those of its part in `A`, up to sign, and this part is divisible by `M`.
  have hn_forms : zRowBlockDiagonal T * linkMatrix k * n = 0 := by
    rw [hn_z]
    simp [← Matrix.mul_assoc, ← Matrix.map_mul, hm_forms]
  have h_products : (isotropicRows (T.frameGram k))ᴴ * -n.toRows₁ = Y * n.toRows₂.toRows₁ :=
    isotropicRows_conjTranspose_mul_eq hn_orth hn_forms
  have h_mem (i : Fin r) : (Y * (S.classCoordX₀ c * (finAdeleMatrix p * a.val))).col i ∈
      S.ideleM • colLattice (Ô E) (isotropicRows (T.frameGram k))ᴴ := by
    let u : Fin 𝔰.ϱ → 𝔸f E := -(S.ideleM⁻¹ • n.toRows₁.col i)
    have hu_mem : (isotropicRows (T.frameGram k))ᴴ *ᵥ u ∈ colLattice (Ô E)
      (isotropicRows (T.frameGram k))ᴴ :=
      ⟨u, fun b ↦ hn_level.neg b i, rfl⟩
    have h_col : S.ideleM • ((isotropicRows (T.frameGram k))ᴴ *ᵥ u) =
        ((isotropicRows (T.frameGram k))ᴴ * -n.toRows₁).col i := by
      rw [← mulVec_smul, smul_neg, smul_inv_smul]
      rfl
    rw [← h_middle, ← h_products, ← h_col]
    exact smul_mem_pointwise_smul _ _ _ hu_mem
  -- `L` has finite index in the saturated lattice `Λ` of `V`.
  let Λ : Submodule (Ô E) (𝔰.κ → 𝔸f E) := saturatedLattice (S.gram_classCoordX₀ c) V
  have h_index : submoduleIndex L Λ = mappedLatticeIntersectionIndex (S.gram_classCoordX₀ c) V Y
      (S.ideleM • colLattice (Ô E) (isotropicRows (T.frameGram k))ᴴ) := by
    rw [submoduleIndex_inf_of_le le_rfl, submoduleIndex_termLattice]
  obtain ⟨h_le, -, h_finite⟩ :
      (sublatticeDiscriminant (S.gram_classCoordX₀ c) V * submoduleIndex L Λ) ^ 2 ≤ S.linkDiscSq m a
        ∧
        0 < sublatticeDiscriminant (S.gram_classCoordX₀ c) V ∧ 1 ≤ submoduleIndex L Λ := by
    rw [h_index, h_disc]
    exact sublatticeDiscriminant_mul_index_sq_le (S.gram_classCoordX₀ c) V h_rank.symm le_rfl h_det
      a
      h_int Y h_mem
  obtain ⟨h_lattice, h_disc_eq⟩ : IsLatticeOfRank (finrank E V) L ∧
      discriminant (finrank E V) L = discriminant (finrank E V) Λ * submoduleIndex L Λ :=
    (isLatticeOfRank_saturatedLattice _ V).of_le_and_discriminant_eq_mul_index inf_le_left
      (Nat.one_le_iff_ne_zero.1 h_finite)
  rw [h_disc_eq, discriminant_saturatedLattice]
  exact ⟨h_rank, h_lattice, h_le⟩

end PoincareMap.BesselSeriesData
