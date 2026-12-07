module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.LinkLattice
public import KeyTheorems.PoincareMap.RemainingTerms.Links.LinkVectors
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Congruence bounds for lifts of a link

Read the link in the class lattice and compare the minor of the two forms
on the last frame vector with the discriminant of the lifted lattice.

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

omit [HasPrimitiveRoot5040 E]

/-- Let `n = S.classCoord c * finAdeleMatrix t * w` be the coordinates of the adelic combinations
`t w` of rational vectors in the basis of the lattice of the class `c`. Let
`k = S.translateByClassReps c c' γ` be the matrix of `γ` in the bases of the lattices of `c` and
`c'`. The products with `z` on both halves (`zRowBlockDiagonal`) for `S.latticeMiddle` take the same
values on `linkMatrix k * n` as those for `S.ratMiddle` take on `linkMatrix γ * t * w`. -/
lemma zRowBlockDiagonal_mul_linkMatrix_mul_classCoord {ρ : Type} [Fintype ρ] (c c' : S.Classes)
    (γ : S.G E) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)) :
    zRowBlockDiagonal (S.latticeMiddle (𝔸f E)) * linkMatrix (S.translateByClassReps c c' γ) *
        (S.classCoord c * finAdeleMatrix t * w) =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) *
        (finAdeleMatrix (linkMatrix γ * t) * w) := by
  -- Both sides are the products with the last column of each of the two frames.
  rw [← framePair_last_eq_zRowBlockDiagonal_mul, ← Matrix.mul_assoc,
    framePair_translateByClassReps_mul_classCoord,
    framePair_last_eq_zRowBlockDiagonal_mul]
  simp [Matrix.mul_assoc]

/-- Let the columns of the rational matrix `t` be orthogonal to `A` and `γ A`
(`isotropicFramePair γ`). Then the coordinates of the adelic combinations `t w` in the basis of the
lattice of the class `c` are orthogonal to `A` and `k A`, where `k` is the matrix of `γ` in the
bases of the lattices of `c` and `c'`. -/
lemma isotropicFramePair_mul_classCoord_eq_zero {γ : S.G E} {ρ : Type} [Fintype ρ]
    (c c' : S.Classes) {t : Matrix 𝔰.BesselIndex ρ E}
    (h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0) (w : Matrix ρ τ (𝔸f E)) :
    (isotropicFramePair (S.translateByClassReps c c' γ))ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
      (S.classCoord c * finAdeleMatrix t * w) = 0 := by
  rw [← Matrix.mul_assoc, framePair_translateByClassReps_mul_classCoord, h_orth]
  simp

/-- If the first half of the images `linkMatrix γ * t * w` of adelic combinations `t w` of rational
vectors is a matrix `p` in `X₀`, the middle part of the coordinates of `t w` in the basis of the
lattice of the class `c` is `S.classCoordX₀ c * p`. -/
lemma toRows_classCoord_mul {γ : S.G E} {ρ : Type} [Fintype ρ] (c : S.Classes)
    {t : Matrix 𝔰.BesselIndex ρ E} {w : Matrix ρ τ (𝔸f E)} {p : Matrix 𝔰.κ τ (𝔸f E)}
    (hp : (finAdeleMatrix (linkMatrix γ * t) * w).toRows₁ = fromRows p 0) :
    (S.classCoord c * finAdeleMatrix t * w).toRows₂.toRows₁ = S.classCoordX₀ c * p := by
  -- The first half of the images is the middle part of `t w`, and `S.classCoord c` is block
  -- diagonal.
  classical
  have h_middle : (finAdeleMatrix t * w).toRows₂.toRows₁ = fromRows p 0 := by
    rw [← hp]
    simp [← ext_iff, linkMatrix, mul_apply, Matrix.one_apply]
  have h_block (q : Matrix 𝔰.BesselIndex τ (𝔸f E)) :
      q.toRows₂.toRows₁ = fromRows p 0 →
        (S.classCoord c * q).toRows₂.toRows₁ = S.classCoordX₀ c * p := by
    simp +contextual [← ext_iff, classCoord_eq_fromBlocks, mul_apply]
  rw [Matrix.mul_assoc, h_block _ h_middle]

end

section

variable {c c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

/-- Let the columns of `m` be orthogonal to those of `y` for `S.positivePairGram`, and let the columns of
`(m | y) f` lie in the lattice `L⁺_γ` of the link of `γ` for the class `c` (`HasLevelLifts c γ`).
Then there are adelic changes of basis `a`, `v` and a shear `z` such that the columns of `m a` and
of `m z + y v` lie in `L⁺_γ`, and the squared discriminant `S.linkDiscSq` of `(m | y) f` is the
product of those of `m a` and `y v`. -/
lemma HasLevelLifts.exists_orthogonal_split [Fintype τ] [DecidableEq τ] {r : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E} {f : GL (τ ⊕ Fin r) (𝔸f E)}
    (h_lift : HasLevelLifts c γ (finAdeleMatrix (fromCols m y) * f.val))
    (h_orth : mᴴ * S.positivePairGram * y = 0) :
    ∃ (a : GL τ (𝔸f E)) (v : GL (Fin r) (𝔸f E)) (z : Matrix τ (Fin r) (𝔸f E)),
      HasLevelLifts c γ (finAdeleMatrix m * a.val) ∧
      HasLevelLifts c γ (finAdeleMatrix m * z + finAdeleMatrix y * v.val) ∧
      S.linkDiscSq m a * S.linkDiscSq y v = S.linkDiscSq (fromCols m y) f := by
  -- An integral change of basis `V` makes `f * V` block triangular; both block columns of
  -- `finAdeleMatrix (fromCols m y) * f * V` lift.
  obtain ⟨order, hn, h_order⟩ := ValuationPairOps.exists_fullOrder (τ ⊕ Fin r)
  let split := ValuationPairOps.finAdele (E := E)
  let blocks := primitiveBlocks split order order h_order h_order hn f⁻¹.val f.val f.mul_inv
  let a := blocks.1
  let v := blocks.2.1
  let z := blocks.2.2
  have h_prim : IsPrimitiveMatrix (Ô E) (f⁻¹.val * fromBlocks a.val z 0 v.val) :=
    primitiveFromBlocks_of_ops split order order h_order h_order hn f⁻¹.val f.val f.mul_inv
  obtain ⟨V, hV, hV_eq⟩ :
      ∃ V ∈ intGL (τ ⊕ Fin r) (Ô E), V.val = f⁻¹.val * fromBlocks a.val z 0 v.val :=
    isPrimitiveMatrix_iff.1 h_prim
  have hV_int : IsIntMatrix (Ô E) V.val := by
    rw [hV_eq]
    exact h_prim.left
  have h_triangular : f.val * V.val = fromBlocks a.val z 0 v.val := by
    rw [hV_eq, Units.mul_inv_cancel_left]
  have h_blocks : finAdeleMatrix (fromCols m y) * f.val * V.val =
      fromCols (finAdeleMatrix m * a.val) (finAdeleMatrix m * z + finAdeleMatrix y * v.val) := by
    simp [Matrix.mul_assoc, h_triangular, fromCols_map, fromCols_mul_fromBlocks]
  have h_lift' : HasLevelLifts c γ (fromCols (finAdeleMatrix m * a.val)
      (finAdeleMatrix m * z + finAdeleMatrix y * v.val)) := by
    rw [← h_blocks]
    exact h_lift.mul hV_int
  refine ⟨a, v, z, h_lift'.submatrix Sum.inl, h_lift'.submatrix Sum.inr, ?_⟩
  obtain ⟨h_open, h_compact⟩ : IsOpen (Ô E : Set (𝔸f E)) ∧ IsCompact (Ô E : Set (𝔸f E)) :=
    IsAdelic.isOpen_isCompact
  have h_index : genIndex f.val.det = genIndex a.val.det * genIndex v.val.det := by
    rw [← map_mul, ← det_fromBlocks_zero₂₁ a.val z, ← h_triangular, det_mul, map_mul,
      genIndex_det_eq_one h_open h_compact hV, mul_one]
  have h_gram : ((fromCols m y)ᴴ * S.positivePairGram * fromCols m y).det =
      (mᴴ * S.positivePairGram * m).det * (yᴴ * S.positivePairGram * y).det := by
    simp [h_orth, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  simp only [linkDiscSq, h_gram, h_index, map_mul, Rat.cast_mul, abs_mul]
  ring

variable [Fintype τ] {s : S.ResidueGL} {x : ℕ}

/-- Let `γ` be a term over the classes `c`, `c'` with reduction `s`, where `s` is compatible with
the unipotent character (`S.Agrees s`), and let the columns of `w` have integral lifts. Let `ρ`
choose rows among the two `z`-forms `zRowBlockDiagonal`, such that the minor of their values on `w`
is a unit of the finite adeles. Then the generalised index `genIndex` of the minor is at least `x`,
if `x` is at most the norm `S.frameIntersectionPlaceNormProd s` of the product of the places with `S.HasNonzeroFrameIntersectionAt s`, and if
both forms are chosen unless `x = 1`. -/
lemma HasIntegralOrthogonalLinkLifts.le_genIndex_det_zRowBlockDiagonal (hs : S.Agrees s)
    (h_term : γ ∈ S.termsOver c s c') {r : ℕ}
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) (𝔸f E)}
    (h_lift : HasIntegralOrthogonalLinkLifts c γ w) {ρ : Fin r → Unit ⊕ Unit} (hx : x ≤ S.frameIntersectionPlaceNormProd s)
    (hρ : x ≠ 1 → ρ.Bijective)
    (h_unit : IsUnit ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ
      id).det) :
    x ≤ genIndex ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id).det := by
  -- The values of the `z`-forms are products of the lifts `n` with `z` and `γ z`. So the minor is
  -- integral, and divisible by the places at which `s` meets if both forms occur.
  obtain ⟨⟨k, hk_mem⟩, rfl, rfl : k = S.translateByClassReps c c' γ⟩ := h_term
  obtain ⟨ι, _, t, u, h_orth, hn_int, h_eq⟩ := h_lift
  set n : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E) := S.classCoord c * finAdeleMatrix t * u
  have hn_z : zRowBlockDiagonal (S.latticeMiddle (𝔸f E)) *
        linkMatrix (S.translateByClassReps c c' γ) * n =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w := by
    rw [← h_eq]
    exact zRowBlockDiagonal_mul_linkMatrix_mul_classCoord c c' γ t u
  have hn_orth :
      (isotropicFramePair (S.translateByClassReps c c' γ))ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * n
        = 0 :=
    isotropicFramePair_mul_classCoord_eq_zero c c' h_orth u
  have hJn : IsIntMatrix (Ô E) ((S.latticeMiddle (𝔸f E)).splitGram * n) :=
    S.isUnimodular_latticeMiddle.splitGram.isIntMatrix.mul hn_int
  let P : Matrix (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Fin r) (𝔸f E) :=
    (framePair (S.translateByClassReps c c' γ))ᴴ * ((S.latticeMiddle (𝔸f E)).splitGram * n)
  have h_products : (finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id =
      P.submatrix (Sum.map (fun _ : Unit ↦ 𝔰.top) (fun _ : Unit ↦ 𝔰.top) ∘ ρ) id := by
    rw [← hn_z, ← framePair_last_eq_zRowBlockDiagonal_mul, Matrix.mul_assoc]
    rfl
  rw [h_products] at h_unit ⊢
  obtain rfl | h_ne := eq_or_ne x 1
  · have hP_int : IsIntMatrix (Ô E) P :=
      (isIntMatrix_framePair hk_mem.isIntMatrix).conjTranspose.mul hJn
    exact_mod_cast one_le_genIndex (IsIntMatrix.det_mem fun a b ↦ hP_int _ b) h_unit
  · have hP_zero : P.submatrix (Sum.map castSucc castSucc) id = 0 := by
      rwa [Matrix.mul_assoc] at hn_orth
    exact le_genIndex_det_of_le_frameIntersectionPlaceNormProd hs hJn hP_zero (.ofBijective ρ (hρ h_ne)) h_unit hx

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j ≤ ϱ + 1` (`S.HasCellRank`): in particular the leading minor of order
`j` of the matrix of products of the standard frame with its image under `γ` is nonzero. Take a
principal minor of order `r`, on the indices chosen by `ρ`, of the Gram matrix of `z⁺` and
`Υ_γ⁻¹ z⁺` (`linkVectors γ`), where `r = 2` is allowed only at the top cell rank `j = ϱ + 1`. Its
absolute norm is at most `(G / μ) ^ 2`. Here `μ = S.normalizedLeadingMinorNorm j γ` is the normalised norm of that
leading minor, and `G` is the maximum of `N ^ f * μ` and of `S.termDiscNorm γ`, the product of the
moduli of the discriminant `S.termDisc γ` of the frames. The prime `N = S.N` of the filling is the
norm of `z⁺`, and `f` is the number of infinite places. -/
lemma HasCellRank.abs_norm_minor_gram_linkVectors_mul_le (h_cell : S.HasCellRank j γ) {r : ℕ}
    (hr : r ≤ 1 + (j - 𝔰.ϱ)) {ρ : Fin r → Fin 2} (hρ : ρ.Injective) :
    |(Algebra.norm ℚ
        (((linkVectors γ)ᴴ * S.positiveMiddleGram * linkVectors γ).submatrix ρ ρ).det : ℝ)| *
        S.normalizedLeadingMinorNorm j γ ^ 2 ≤
      (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ) ^ 2 := by
  -- The minor is `1`, `N` or the Gram determinant, of modulus `N² |S.termDisc γ| / |δ|²` at each
  -- place, where `δ` is the leading minor of order `j` of the products of the frames.
  have h_minor : 0 < S.normalizedLeadingMinorNorm j γ := h_cell.normalizedLeadingMinorNorm_pos
  obtain _ | _ | r := r
  · grw [← le_max_right, ← S.N_prime.one_le]
    simp
  · have h_entry : ((linkVectors γ)ᴴ * S.positiveMiddleGram * linkVectors γ) (ρ 0) (ρ 0) = S.N := by
      rw [gram_linkVectors]
      generalize ρ 0 = i
      fin_cases i <;> rfl
    have h_norm : |(Algebra.norm ℚ (S.N : E) : ℝ)| = (S.N ^ numInfPlaces E) ^ 2 := by
      simp [abs_norm_eq_prod_norm_sq, ← pow_mul, mul_comm]
    rw [det_fin_one, submatrix_apply, h_entry, h_norm, ← mul_pow]
    grw [← le_max_right]
  · have hρ_bij : ρ.Bijective := hρ.bijective_of_nat_card_le (by simp)
    have h_det : (((linkVectors γ)ᴴ * S.positiveMiddleGram * linkVectors γ).submatrix ρ ρ).det =
        ((linkVectors γ)ᴴ * S.positiveMiddleGram * linkVectors γ).det :=
      det_submatrix_equiv_self (.ofBijective ρ hρ_bij) _
    have h_top : j - 𝔰.ϱ = 1 := by lia
    have h_ne (v : NumberField.InfinitePlace E) :
        ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ≠ 0 := by
      simpa using h_cell.leadingMinor_ne_zero
    have h_norm : |(Algebra.norm ℚ ((linkVectors γ)ᴴ * S.positiveMiddleGram * linkVectors γ).det : ℝ)| *
        S.normalizedLeadingMinorNorm j γ ^ 2 = S.termDiscNorm γ ^ 2 := by
      simp only [termDiscNorm, normalizedLeadingMinorNorm, h_top, abs_norm_eq_prod_norm_sq,
        h_cell.norm_det_gram_linkVectors]
      have h_prod := prod_ne_zero_iff.2 fun v (_ : v ∈ univ) ↦ h_ne v
      have hN : (S.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
      simp [field, prod_pow, pow_mul, prod_mul_distrib, prod_div_distrib]
    grw [h_det, h_norm, termDiscNorm, ← le_max_left]

/-- **The part seen by the `z`-forms.** Let `γ` have cell rank `j` and be a term over the classes
`c`, `c'` with reduction `s`, where `s` is compatible with the unipotent character (`S.Agrees s`).
Let the `r` columns of `y` lie in the link, where `r ≤ 2`, and `r ≤ 1` unless `j = ϱ + 1`. Let the
two `z`-forms `zRowBlockDiagonal` be injective on their span, and let them take the same values on
the basis `y v` as on a matrix `w` that has integral lifts. Then the squared discriminant of the
lattice with basis `y v` is at least `(x * μ / G) ^ 2`. Here `μ = S.normalizedLeadingMinorNorm j γ` is the normalised
norm of the leading minor of order `j` of the products of the frames, and `G` is the maximum of
`S.termDiscNorm γ` and `N ^ f * μ`, where the prime `N = S.N` of the filling is the norm of `z⁺` and
`f` is the number of infinite places. The number `x` is at most the norm `S.frameIntersectionPlaceNormProd s` of the
product of the places with `S.HasNonzeroFrameIntersectionAt s`, and `x = 1` unless `r = 2`. -/
lemma normalizedLeadingMinorNorm_sq_le_linkDiscSq_mul (hs : S.Agrees s) (h_term : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (hx : x ≤ S.frameIntersectionPlaceNormProd s) {r : ℕ} (hr_le : r ≤ 1 + (j - 𝔰.ϱ))
    (hr_eq : x ≠ 1 → r = 2) {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E}
    (hy_le : colSpan y ≤ link γ) (hy_inv : HasLeftInv (zRowBlockDiagonal (S.ratMiddle E) * y))
    (v : GL (Fin r) (𝔸f E)) {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) (𝔸f E)}
    (h_lift : HasIntegralOrthogonalLinkLifts c γ w)
    (h_forms : finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E) * y) * v.val) :
    x ^ 2 * S.normalizedLeadingMinorNorm j γ ^ 2 ≤
      S.linkDiscSq y v * (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ) ^ 2 := by
  -- The `z`-forms are the products with the pairs `ε` over `-z⁺` and `-Υ_γ⁻¹ z⁺`. Choose `r` of
  -- them, by `ρ`, that pair nondegenerately with `y`. The determinant of the pairing has index at
  -- least `x`, so the squared discriminant of the lattice is at least `x ^ 2 / D`, where `D` is
  -- the absolute norm of their Gram determinant.
  let ε : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Unit ⊕ Unit) E := linkVectorPairs γ
  have hε_repr : εᴴ * S.positivePairGram * y = zRowBlockDiagonal (S.ratMiddle E) * y :=
    linkVectorPairs_mul_positivePairGram_mul hy_le
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin r → Unit ⊕ Unit,
      ((zRowBlockDiagonal (S.ratMiddle E) * y).submatrix ρ id).det ≠ 0 :=
    not_forall.1 (det_eval_eq_zero_iff_not_linearIndependent.not_left.2
      (mulVec_injective_iff.1 hy_inv.injective_mulVec))
  have hρ_inj : ρ.Injective := by
    intro a b h_eq
    by_contra h_ne
    exact hρ (det_zero_of_row_eq h_ne (by simp [funext_iff, h_eq]))
  let e : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E := ε.submatrix id ρ
  have he_repr : eᴴ * S.positivePairGram * y = (zRowBlockDiagonal (S.ratMiddle E) * y).submatrix ρ id :=
    congrArg (fun A ↦ A.submatrix ρ id) hε_repr
  have h_pairing : (1 : GL (Fin r) (𝔸f E)).valᴴ * (finAdeleMatrix (eᴴ * S.positivePairGram * y) * v.val) =
      (finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id := by
    rw [h_forms, he_repr, Units.val_one, conjTranspose_one, Matrix.one_mul]
    rfl
  have h_gram : eᴴ * S.positivePairGram * e =
      ((linkVectors γ)ᴴ * S.positiveMiddleGram * linkVectors γ).submatrix
        (zFormIndex ∘ ρ) (zFormIndex ∘ ρ) :=
    congrArg (fun A ↦ A.submatrix ρ ρ) (gram_linkVectorPairs γ)
  have h_index :
      IsUnit ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id).det →
      x ≤ genIndex ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id).det :=
    h_lift.le_genIndex_det_zRowBlockDiagonal hs h_term hx
      fun h_ne ↦ hρ_inj.bijective_of_nat_card_le (by simp [hr_eq h_ne])
  rw [← h_pairing] at h_index
  set D : ℝ := |(Algebra.norm ℚ (eᴴ * S.positivePairGram * e).det : ℝ)| with hD
  have h_liouville : x ^ 2 ≤ S.linkDiscSq y v * D := by
    have h_det : (eᴴ * S.positivePairGram * y).det ≠ 0 := by rwa [he_repr]
    refine (liouville_gram positivePairGram_posDef e y 1 v h_det x.cast_nonneg h_index).trans_eq ?_
    rw [Units.val_one, det_one, map_one, linkDiscSq]
    ring
  have h_minor : D * S.normalizedLeadingMinorNorm j γ ^ 2 ≤
      (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ) ^ 2 := by
    rw [hD, h_gram]
    exact h_cell.abs_norm_minor_gram_linkVectors_mul_le hr_le (zFormIndex_injective.comp hρ_inj)
  have h_nonneg : 0 ≤ S.linkDiscSq y v := by
    unfold linkDiscSq
    positivity
  grw [h_liouville, mul_assoc, h_minor]

end

end PoincareMap.BesselSeriesData
