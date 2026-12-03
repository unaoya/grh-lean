module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.CommonLinkLattice

/-!
# Congruence bounds for intersecting links

The corank measures the drop from a link to its intersection with a second link.
The congruence of the two rational terms in one residue block controls the
pairing of the complementary columns. This gives a discriminant bound for a
term lattice cut by the common link projection.

## Relation to the literature

Source: new. Part of the gain for pairs of terms in the Poincaré map estimate, shown for this proof.
-/

@[expose] public section

open New PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling New.Filling

open NumberField Matrix Module Pointwise ComplexOrder

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
  {j j' : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {γ γ' : S.G E} {s : S.ResidueGL} {x : ℕ}

/-! ### Ranks -/

omit [HasPrimitiveRoot5040 E] in
lemma commonLinkX₀Projection_comm : commonLinkX₀Projection γ γ' = commonLinkX₀Projection γ' γ := by
  rw [commonLinkX₀Projection, commonLinkX₀Projection, inf_comm (link γ')]

omit [HasPrimitiveRoot5040 E] in
lemma linkCorank_comm : S.linkCorank γ γ' = S.linkCorank γ' γ := by
  rw [linkCorank, linkCorank, inf_comm]

omit [HasPrimitiveRoot5040 E] in
/-- The corank `S.linkCorank γ γ'`, the codimension of the intersection of the links of `γ` and
`γ'` in each of them, vanishes exactly if the links are equal. -/
lemma linkCorank_eq_zero_iff : S.linkCorank γ γ' = 0 ↔ link γ = link γ' := by
  rw [linkCorank, Nat.sub_eq_zero_iff_le]
  refine ⟨fun h_le ↦ ?_, fun h_link ↦ by rw [← h_link, inf_idem, finrank_link]⟩
  have h_left : link γ ⊓ link γ' = link γ :=
    Submodule.eq_of_le_of_finrank_le inf_le_left ((finrank_link γ).trans_le h_le)
  have h_right : link γ ⊓ link γ' = link γ' :=
    Submodule.eq_of_le_of_finrank_le inf_le_right ((finrank_link γ').trans_le h_le)
  exact h_left.symm.trans h_right

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j`. The codimension in `X₀` of `commonLinkX₀Projection γ γ'`, the space of the
vectors that both links send to one vector of `X₀`, is at most `c⁺ + (j - ϱ)`. Here
`c⁺ = S.linkCorank γ γ'` is the codimension of the intersection of the links in each of them, and
the natural number `j - ϱ` is `1` at the top rank and `0` below. -/
lemma le_finrank_commonLinkX₀Projection_add (h_cell : S.HasCellRank j γ) (γ' : S.G E) :
    𝔰.k ≤ finrank E (commonLinkX₀Projection γ γ') + S.linkCorank γ γ' + (j - 𝔰.ϱ) := by
  have h_linked : finrank E (preimageX₀UnderLinkIsometry γ) + (j - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_preimageX₀UnderLinkIsometry_add_sub
  have h_inf : finrank E (preimageX₀UnderLinkIsometry γ) + finrank E ↥(link γ ⊓ link γ') ≤
      finrank E (commonLinkX₀Projection γ γ') + (𝔰.k + 1) := finrank_preimageX₀UnderLinkIsometry_add_finrank_inf_le γ γ'
  rw [linkCorank]
  omega

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` have cell ranks and the same link. Then `𝗀 = S.termDisc` vanishes at `γ` if and
only if it vanishes at `γ'`. -/
lemma termDisc_eq_zero_iff_of_link_eq (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ')
    (h_link : link γ = link γ') : S.termDisc γ = 0 ↔ S.termDisc γ' = 0 := by
  -- The link determines `X₀^γ`, which is `X₀` if `𝗀 = 0` and a hyperplane of `X₀` otherwise.
  have h_linked : preimageX₀UnderLinkIsometry γ = preimageX₀UnderLinkIsometry γ' := by
    rw [preimageX₀UnderLinkIsometry, preimageX₀UnderLinkIsometry, linkIsometry_eq_iff.2 h_link]
  have h_rank : finrank E (preimageX₀UnderLinkIsometry γ) + (j.val - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_preimageX₀UnderLinkIsometry_add_sub
  have h_rank' : finrank E (preimageX₀UnderLinkIsometry γ') + (j'.val - 𝔰.ϱ) = 𝔰.k := h_cell'.finrank_preimageX₀UnderLinkIsometry_add_sub
  rw [h_linked] at h_rank
  have h_top : 𝔰.ϱ < j.val ↔ 𝔰.ϱ < j'.val := by omega
  rw [h_cell.lt_iff_termDisc_ne_zero, h_cell'.lt_iff_termDisc_ne_zero] at h_top
  exact not_iff_not.1 h_top

/-! ### The congruence -/

omit [HasPrimitiveRoot5040 E] in
/-- Let `a` have absolute value `r` at every complex embedding of the CM type, and let `f` be the
number of infinite places. Multiplying an `i × i` matrix by `a` multiplies the absolute norm to
`ℚ` of its determinant by `r ^ (2 i f)`. -/
lemma abs_norm_det_smul {i : ℕ} {a : E} {r : ℝ} (ha : ∀ v : InfinitePlace E, ‖Φ v a‖ = r)
    (A : Matrix (Fin i) (Fin i) E) :
    |(Algebra.norm ℚ (a • A).det : ℝ)| =
      r ^ (2 * i * numInfPlaces E) * |(Algebra.norm ℚ A.det : ℝ)| := by
  rw [abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq, det_smul]
  simp only [map_mul, map_pow, norm_mul, norm_pow, ha, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

omit [HasPrimitiveRoot5040 E] in
/-- The form of `X₀ ⊥ E z⁺` is positive definite at every complex embedding `Φ w` of the CM type. -/
lemma positiveMiddleGram_posDef (w : InfinitePlace E) : (S.positiveMiddleGram.map (Φ w)).PosDef := by
  simp [positiveMiddleGram, diagonal_map, S.N_prime.pos]

omit [HasPrimitiveRoot5040 E] in
/-- Let `b` and `b'` be `i` columns with the same Gram matrix in `X₀ ⊥ E z⁺`, so that `b' = u b`
for an isometry `u`. Then the absolute norm to `ℚ` of the Gram determinant of `b - b' = (1 - u) b`
is at most `4 ^ (2 i f)` times that of `b`, where `f` is the number of infinite places: at each
place the first is at most `4 ^ i` times the second in modulus. -/
lemma abs_norm_det_gram_sub_le {i : ℕ} {b b' : Matrix 𝔰.MiddleIndex (Fin i) E}
    (h_gram : b'ᴴ * S.positiveMiddleGram * b' = bᴴ * S.positiveMiddleGram * b) :
    |(Algebra.norm ℚ ((b - b')ᴴ * S.positiveMiddleGram * (b - b')).det : ℝ)| ≤
      (2 ^ 2) ^ (2 * i * numInfPlaces E) *
        |(Algebra.norm ℚ (bᴴ * S.positiveMiddleGram * b).det : ℝ)| := by
  -- The Gram matrices of `b - b'` and `b + b'` are positive and add up to `4` times that of `b`,
  -- which is `Θ + Θᴴ`. So the determinant of the first is at most `2 ^ i ‖det Θ‖` at each place
  -- (`ostrowski_taussky`).
  let Θ : Matrix (Fin i) (Fin i) E := (2 : E) • (bᴴ * S.positiveMiddleGram * b)
  have h_herm : S.positiveMiddleGramᴴ = S.positiveMiddleGram := by
    ext (a | a) (a' | a') <;> simp [positiveMiddleGram, diagonal_apply, eq_comm, apply_ite star]
  have h_sum : Θ + Θᴴ - (b - b')ᴴ * S.positiveMiddleGram * (b - b') =
      (b + b')ᴴ * S.positiveMiddleGram * (b + b') := by
    simp only [Θ, conjTranspose_mul, conjTranspose_conjTranspose, h_herm,
      conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, ← Matrix.mul_assoc, h_gram, two_smul]
    abel
  have h_pos (w : InfinitePlace E) (a : Matrix 𝔰.MiddleIndex (Fin i) E) :
      ((aᴴ * S.positiveMiddleGram * a).map (Φ w)).PosSemidef := by
    simpa [map_conjTranspose] using
      (positiveMiddleGram_posDef w).posSemidef.conjTranspose_mul_mul_same (a.map (Φ w))
  have h_place (w : InfinitePlace E) :
      ‖Φ w ((b - b')ᴴ * S.positiveMiddleGram * (b - b')).det‖ ≤ 2 ^ i * ‖Φ w Θ.det‖ := by
    have h_rest : ((Θ + Θᴴ - (b - b')ᴴ * S.positiveMiddleGram * (b - b')).map (Φ w)).PosSemidef := by
      rw [h_sum]
      exact h_pos w (b + b')
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), map_conjTranspose] at h_rest
    simpa [RingHom.map_det] using ostrowski_taussky (h_pos w (b - b')) h_rest
  have h_two (w : InfinitePlace E) : ‖Φ w (2 : E)‖ = 2 := by simp [map_ofNat]
  calc
    _ ≤ 2 ^ (2 * i * numInfPlaces E) * |(Algebra.norm ℚ Θ.det : ℝ)| := by
      rw [abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq]
      grw [h_place]
      simp [mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_comm]
    _ = (2 ^ 2) ^ (2 * i * numInfPlaces E) *
        |(Algebra.norm ℚ (bᴴ * S.positiveMiddleGram * b).det : ℝ)| := by
      rw [abs_norm_det_smul h_two, ← mul_assoc, ← mul_pow, sq]

/-- The matrix whose columns are the vectors `y₀ + λ z⁺` of `X₀ ⊥ E z⁺` attached to the columns
`(y₀ + λ' z, y₀' + λ z)` of `y`. -/
def sourceCols {σ : Type} (y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E) :
    Matrix 𝔰.MiddleIndex σ E :=
  (of fun a : σ ↦ linkSource E 𝔰 (y.col a))ᵀ

omit [HasPrimitiveRoot5040 E] in
/-- The entries of `yᴴ Q y'` are the values of the form with matrix `Q` on the columns of `y` and
`y'`. -/
lemma conjTranspose_mul_mul_apply_eq_dotProduct {m σ : Type} [Fintype m] (Q : Matrix m m E)
    (y y' : Matrix m σ E) (a a' : σ) :
    (yᴴ * Q * y') a a' = star (y.col a) ⬝ᵥ Q *ᵥ y'.col a' := by
  rw [Matrix.mul_assoc]
  rfl

omit [HasPrimitiveRoot5040 E] in
/-- Let `y` be a matrix whose columns span a submodule of `link γ`. Its Gram matrix for
`S.positivePairGram`, the positive form on pairs of middle vectors, equals the Gram matrix for
`S.positiveMiddleGram` of the vectors `sourceCols y` of `X₀ ⊥ E z⁺`. -/
lemma gram_positivePairGram_eq_gram_sourceCols {i : ℕ}
    {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hy : colSpan y ≤ link γ) :
    yᴴ * S.positivePairGram * y = (sourceCols y)ᴴ * S.positiveMiddleGram * sourceCols y := by
  ext a a'
  simp only [conjTranspose_mul_mul_apply_eq_dotProduct]
  exact positivePairGram_form_of_mem_link (col_mem_of_colSpan_le hy a) (col_mem_of_colSpan_le hy a')

omit [HasPrimitiveRoot5040 E] in
/-- A pair of middle vectors `(y₀ + λ' z, y₀' + λ z)` has the source `y₀ + λ z⁺` and the target
`y₀' + λ' z⁺` in `X₀ ⊥ E z⁺`. Let the columns of `y` and `y'` lie in the links of `γ` and `γ'`, and
let `Υ_γ b' = Υ_γ' (sourceCols y')`. Then the products of `y` with `y'` for `S.linkForm`, the
difference of the forms on the two middle vectors, are those of `sourceCols y` with
`sourceCols y' - b'` for the form `S.positiveMiddleGram`. -/
lemma gram_linkForm_eq_gram_sourceCols_sub {i : ℕ}
    {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hy : colSpan y ≤ link γ)
    (hy' : colSpan y' ≤ link γ') {b' : Matrix 𝔰.MiddleIndex (Fin i) E}
    (hb' : ∀ l : Fin i, linkIsometry γ (b'.col l) = linkIsometry γ' ((sourceCols y').col l)) :
    yᴴ * S.linkForm * y' = (sourceCols y)ᴴ * S.positiveMiddleGram * (sourceCols y' - b') := by
  rw [Matrix.mul_sub]
  ext l l'
  simp only [Matrix.sub_apply, conjTranspose_mul_mul_apply_eq_dotProduct]
  have h_col : (sourceCols y).col l = linkSource E 𝔰 (y.col l) := rfl
  have h_col' : (sourceCols y').col l' = linkSource E 𝔰 (y'.col l') := rfl
  rw [dotProduct_linkForm_mulVec_eq_sub, ← dotProduct_positiveMiddleGram_mulVec_linkIsometry γ _
    (b'.col l'), hb', h_col, h_col',
    ← linkIsometry_linkSource (col_mem_of_colSpan_le hy l),
    ← linkIsometry_linkSource (col_mem_of_colSpan_le hy' l')]

/-- Let `y v` and `y' v'` be lattices of rank `i` in the links of `γ` and `γ'`, given by rational
columns and adelic bases. Suppose that `S.linkForm`, the difference of the forms on the two middle
vectors of a pair, pairs `y` with `y'` nondegenerately and the lattices with values in `M Ô`, for
the level `M = S.M`. Then the product of their squared discriminants `S.linkDiscSq` is at least
`(M / 2) ^ (4 i f)`, where `f` is the number of infinite places. -/
lemma one_le_mul_linkDiscSq {i : ℕ} {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E}
    (hy : colSpan y ≤ link γ) (hy' : colSpan y' ≤ link γ') {v v' : GL (Fin i) (𝔸f E)}
    (h_det : (yᴴ * S.linkForm * y').det ≠ 0)
    (h_int : IsIntMatrix (Ô E)
      (v.valᴴ * (finAdeleMatrix ((S.M⁻¹ : E) • (yᴴ * S.linkForm * y')) * v'.val))) :
    1 ≤ ((2 / S.M : ℝ) ^ (2 * i * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq y v * S.linkDiscSq y' v') := by
  -- Let `a`, `b` be the vectors of `X₀ ⊥ E z⁺` under `y`, `y'`, and `u = Υ_γ⁻¹ Υ_γ'`. The pairing
  -- is that of `a` with `(1 - u) b`, so `a / M` and `(1 - u) b` pair integrally.
  let a : Matrix 𝔰.MiddleIndex (Fin i) E := sourceCols y
  let b : Matrix 𝔰.MiddleIndex (Fin i) E := sourceCols y'
  let ub : Matrix 𝔰.MiddleIndex (Fin i) E :=
    (of fun l : Fin i ↦ (linkIsometry γ).symm (linkIsometry γ' (b.col l)))ᵀ
  have h_ub (l : Fin i) : linkIsometry γ (ub.col l) = linkIsometry γ' (b.col l) :=
    (linkIsometry γ).apply_symm_apply _
  have h_isometry : ubᴴ * S.positiveMiddleGram * ub = bᴴ * S.positiveMiddleGram * b := by
    ext l l'
    simp only [conjTranspose_mul_mul_apply_eq_dotProduct]
    rw [← dotProduct_positiveMiddleGram_mulVec_linkIsometry γ, h_ub, h_ub,
      dotProduct_positiveMiddleGram_mulVec_linkIsometry]
  have h_form : yᴴ * S.linkForm * y' = aᴴ * S.positiveMiddleGram * (b - ub) :=
    gram_linkForm_eq_gram_sourceCols_sub hy hy' h_ub
  have h_pairing : ((S.M⁻¹ : E) • a)ᴴ * S.positiveMiddleGram * (b - ub) =
      (S.M⁻¹ : E) • (yᴴ * S.linkForm * y') := by
    simp [h_form]
  have h_left : ((S.M⁻¹ : E) • a)ᴴ * S.positiveMiddleGram * ((S.M⁻¹ : E) • a) =
      (S.M⁻¹ : E) ^ 2 • (aᴴ * S.positiveMiddleGram * a) := by
    simp [smul_smul, sq]
  have h_det' : (((S.M⁻¹ : E) • a)ᴴ * S.positiveMiddleGram * (b - ub)).det ≠ 0 := by
    rw [h_pairing]
    simpa [Nat.Prime.ne_zero] using h_det
  rw [← h_pairing] at h_int
  -- Liouville's inequality for this integral pairing, with the bounds for the Gram determinants.
  have h_liouville : (1 : ℝ) ^ 2 ≤ genIndex v.val.det ^ 2 *
      (|(Algebra.norm ℚ (((S.M⁻¹ : E) • a)ᴴ * S.positiveMiddleGram * ((S.M⁻¹ : E) • a)).det : ℝ)| *
          |(Algebra.norm ℚ ((b - ub)ᴴ * S.positiveMiddleGram * (b - ub)).det : ℝ)| *
        genIndex v'.val.det ^ 2) :=
    liouville_gram positiveMiddleGram_posDef ((S.M⁻¹ : E) • a) (b - ub) v v' h_det'
      zero_le_one (one_le_genIndex h_int.det_mem)
  have h_scalar (w : InfinitePlace E) : ‖Φ w ((S.M⁻¹ : E) ^ 2)‖ = (S.M : ℝ)⁻¹ ^ 2 := by simp
  rw [linkDiscSq, linkDiscSq, gram_positivePairGram_eq_gram_sourceCols hy,
    gram_positivePairGram_eq_gram_sourceCols hy']
  calc
    (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
    _ ≤ _ := h_liouville
    _ ≤ genIndex v.val.det ^ 2 * (((S.M : ℝ)⁻¹ ^ 2) ^ (2 * i * numInfPlaces E) *
          |(Algebra.norm ℚ (aᴴ * S.positiveMiddleGram * a).det : ℝ)| *
          ((2 ^ 2) ^ (2 * i * numInfPlaces E) *
            |(Algebra.norm ℚ (bᴴ * S.positiveMiddleGram * b).det : ℝ)|) *
        genIndex v'.val.det ^ 2) := by
      rw [h_left, abs_norm_det_smul h_scalar]
      gcongr
      exact abs_norm_det_gram_sub_le h_isometry
    _ = _ := by
      simp only [div_eq_mul_inv, mul_pow, ← pow_mul, a, b]
      ring

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `m` lie in the link of `γ'` and span the link of `γ` together with those of
`y`. Let the columns of `y'` lie in the link of `γ'` and be independent modulo the intersection of
the links. Then `S.linkForm`, the difference of the forms on the two middle vectors of a pair,
pairs `y` and `y'` nondegenerately. -/
lemma det_conjTranspose_mul_linkForm_mul_ne_zero {ρ : Type} [Fintype ρ] {i : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) ρ E}
    {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hm : colSpan m ≤ link γ')
    (hmy : colSpan (fromCols m y) = link γ) (hy' : colSpan y' ≤ link γ')
    (hy'_indep : ∀ t : Fin i → E, y' *ᵥ t ∈ link γ' ⊓ link γ → t = 0) :
    (yᴴ * S.linkForm * y').det ≠ 0 := by
  classical
  -- A vector `y' t` orthogonal to `y` is orthogonal to `link γ`, which is its own orthogonal, so it
  -- lies in both links and `t = 0`.
  intro h_zero
  obtain ⟨t, ht_ne, ht⟩ : ∃ t : Fin i → E, t ≠ 0 ∧ (yᴴ * S.linkForm * y') *ᵥ t = 0 :=
    exists_mulVec_eq_zero_iff.2 h_zero
  have h_mem' : y' *ᵥ t ∈ link γ' := hy' ⟨t, rfl⟩
  suffices h_mem : y' *ᵥ t ∈ link γ from ht_ne (hy'_indep t ⟨h_mem', h_mem⟩)
  have h_orth_m : mᴴ *ᵥ S.linkForm *ᵥ y' *ᵥ t = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, gram_linkForm_eq_zero_of_le_link hm hy', zero_mulVec]
  have h_orth_y : yᴴ *ᵥ S.linkForm *ᵥ y' *ᵥ t = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ht]
  rw [mem_link_iff_orthogonal, ← hmy]
  rintro _ ⟨w, rfl⟩
  rw [mulVecLin_apply, star_mulVec_dotProduct, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mulVec, h_orth_m, h_orth_y]
  simp

omit [HasPrimitiveRoot5040 E] in
/-- Let `a w` and `b w'` be adelic combinations of the rational columns `a` and `b`. Their matrix
of products for the form `r B` is `wᴴ (r aᴴ B b) w'`, with `finAdeleMatrix` the diagonal embedding
of rational matrices into adelic ones. -/
lemma gram_finAdeleMatrix_mul {n σ τ ι : Type} [Fintype n] [Fintype σ] [Fintype τ] (r : E)
    (B : Matrix n n E) (a : Matrix n σ E) (b : Matrix n τ E) (w : Matrix σ ι (𝔸f E))
    (w' : Matrix τ ι (𝔸f E)) :
    (finAdeleMatrix a * w)ᴴ * finAdeleMatrix (r • B) * (finAdeleMatrix b * w') =
      wᴴ * (finAdeleMatrix (r • (aᴴ * B * b)) * w') := by
  simp [finAdeleMatrix_conjTranspose, Matrix.mul_assoc]

/-- **The congruence.** Let `γ`, `γ'` lie in `S.termsOver c s c'`.
`D : S.LinkComplementLattice c c' j x γ γ' i` splits the link of `γ` into its intersection with the link of
`γ'` and a complement of rank `i` with a lattice. `D'` does the same for `γ'`, with `j'`, `x'`. The
two lattices are paired nondegenerately by `S.linkForm`, the difference of the forms on the two
middle vectors of a pair, with values in `M Ô` for `M = S.M`. So the product of their squared
discriminants `S.linkDiscSq` is at least `(M / 2) ^ (4 i f)`, where `f = numInfPlaces E` is the
number of infinite places. -/
lemma LinkComplementLattice.one_le_mul_linkDiscSq {x' i : ℕ} (D : S.LinkComplementLattice c c' j x γ γ' i)
    (D' : S.LinkComplementLattice c c' j' x' γ' γ i) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') :
    1 ≤ ((2 / S.M : ℝ) ^ (2 * i * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq D.complCols D.complementBasisChange * S.linkDiscSq D'.complCols D'.complementBasisChange) := by
  classical
  let _ : Fintype D.CommonIndex := D.fintypeCommonIndex
  let _ : Fintype D'.CommonIndex := D'.fintypeCommonIndex
  have h_common : colSpan D.commonCols ≤ link γ' := D.colSpan_common.trans_le inf_le_right
  -- In the pairing of the two lifts the terms along the intersection of the links vanish.
  have h_common_common : D.commonColsᴴ * S.linkForm * D'.commonCols = 0 :=
    gram_linkForm_eq_zero_of_le_link h_common (D'.colSpan_common.trans_le inf_le_left)
  have h_common_compl : D.commonColsᴴ * S.linkForm * D'.complCols = 0 :=
    gram_linkForm_eq_zero_of_le_link h_common D'.colSpan_compl_le
  have h_compl_common : D.complColsᴴ * S.linkForm * D'.commonCols = 0 :=
    gram_linkForm_eq_zero_of_le_link D.colSpan_compl_le (D'.colSpan_common.trans_le inf_le_right)
  refine BesselSeriesData.one_le_mul_linkDiscSq D.colSpan_compl_le D'.colSpan_compl_le
    (det_conjTranspose_mul_linkForm_mul_ne_zero h_common D.colSpan_fromCols D'.colSpan_compl_le
      D'.eq_zero_of_mulVec_mem) ?_
  have h_pair : IsIntMatrix (Ô E)
      ((finAdeleMatrix D.commonCols * D.complShear +
            finAdeleMatrix D.complCols * D.complementBasisChange.val)ᴴ *
          finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) *
        (finAdeleMatrix D'.commonCols * D'.complShear +
          finAdeleMatrix D'.complCols * D'.complementBasisChange.val)) :=
    D.hasIntegralOrthogonalLinkLifts.isIntMatrix_linkForm h_over h_over' D'.hasIntegralOrthogonalLinkLifts
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, gram_finAdeleMatrix_mul,
    h_common_common, h_common_compl, h_compl_common] at h_pair
  simpa using h_pair

/-! ### The congruence and the cut together -/

/-- If `γ` is a term over `(c, s, c')` (it lies in `S.termsOver c s c'`) and has cell rank `j`, then
its gauge `S.congruenceScaledGauge j c c' γ` is positive. -/
lemma congruenceScaledGauge_pos (h_over : γ ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ) :
    0 < S.congruenceScaledGauge j c c' γ := by
  have h_gauge : 0 < S.maxMinorGaugeAndDiscNorm j c c' γ := maxMinorGaugeAndDiscNorm_pos h_over h_cell
  have hM : 0 < S.M := Nat.pos_of_ne_zero (by simp [Nat.Prime.ne_zero])
  unfold congruenceScaledGauge
  positivity

-- Keeps definitional checks from unfolding the finite sums.
/-- **Congruence and cut.** Let `γ`, `γ'` be rational terms over one block. Let `s` agree, let `x`
be at most `S.frameIntersectionPlaceNormProd s`, the product of the norms of the places at which `s` meets, and let `j`,
`j'` be the cell ranks of the terms: `S.HasCellRank j γ` puts `γ` in normal form from the index `j`
on, with a nonzero leading minor of order `j` in the products of the frame with its image.

For each term multiply its torsion index `S.framePairSaturationIndex`, the index of `Λ ∩ A + k (Λ ∩ A)` in
`Λ ∩ (A + k A)` for `k = S.translateByClassReps c c' γ`, by the discriminant of `S.leftTermLatticeInCommonLink`, the
part of its lattice in `commonLinkX₀Projection γ γ'`, the subspace of `X₀` common to the two links. The product
of these two numbers is at most `(2 / M) ^ (2 c⁺ f)` times the product of the gauges `S.congruenceScaledGauge`:
the gauge is the larger of `S.N ^ f * normalizedLeadingMinorNorm` and `termDiscNorm` of the term, divided by its two
isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, `j'` for `γ'`. Here `M = S.M` is the level,
`c⁺ = S.linkCorank γ γ'` is the codimension of the intersection of the links in each and `f` is the
number of infinite places. The bound may be divided by `x ^ 2` if `c⁺ = 0` and `γ` has the top rank
`𝔰.ϱ < j`. -/
lemma framePairSaturationIndex_mul_discriminant_leftTermLatticeInCommonLink_le (h_agrees : S.Agrees s)
    (h_meet : x ≤ S.frameIntersectionPlaceNormProd s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ') :
    S.framePairSaturationIndex (S.translateByClassReps c c' γ) *
          discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') *
        (S.framePairSaturationIndex (S.translateByClassReps c c' γ') *
          discriminant (finrank E (commonLinkX₀Projection γ' γ)) (S.leftTermLatticeInCommonLink c c' γ' γ)) *
        (if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 : ℕ) ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.congruenceScaledGauge j c c' γ * S.congruenceScaledGauge j' c c' γ') := by
  -- Split both links along their intersection. The complements are paired nondegenerately by
  -- `S.linkForm`, and their lattices are paired integrally by `S.linkForm / M`, so the product of
  -- their discriminants is bounded below. In each splitting, the discriminant of the complement
  -- times the torsion index, the discriminant of the common part and `X` is at most the gauge.
  set X : ℕ := if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 with hX
  have hX_le : X ≤ S.frameIntersectionPlaceNormProd s := by
    rw [hX]
    split_ifs
    exacts [h_meet, one_le_frameIntersectionPlaceNormProd s]
  have h_top (h_ne : X ≠ 1) : 𝔰.ϱ < j :=
    by_contra fun h_not ↦ h_ne (ite_eq_right fun h_both ↦ h_not h_both.left)
  have h_corank (h_ne : X ≠ 1) : S.linkCorank γ γ' = 0 :=
    by_contra fun h_not ↦ h_ne (ite_eq_right fun h_both ↦ h_not h_both.right)
  have h_link (h_ne : X ≠ 1) : link γ = link γ' := linkCorank_eq_zero_iff.1 (h_corank h_ne)
  have h_top' (h_ne : X ≠ 1) : 𝔰.ϱ < j' := by
    have h_disc : S.termDisc γ' ≠ 0 :=
      (termDisc_eq_zero_iff_of_link_eq h_cell h_cell' (h_link h_ne)).not.1
        (h_cell.lt_iff_termDisc_ne_zero.1 (h_top h_ne))
    exact h_cell'.lt_iff_termDisc_ne_zero.2 h_disc
  have h_corank' (h_ne : X ≠ 1) : S.linkCorank γ' γ = 0 :=
    linkCorank_eq_zero_iff.2 (h_link h_ne).symm
  obtain ⟨D⟩ : Nonempty (S.LinkComplementLattice c c' j X γ γ' (S.linkCorank γ γ')) :=
    nonempty_linkComplementLattice h_agrees h_over h_cell γ' hX_le h_top h_corank
  obtain ⟨D'⟩ : Nonempty (S.LinkComplementLattice c c' j' X γ' γ (S.linkCorank γ γ')) := by
    rw [linkCorank_comm]
    exact nonempty_linkComplementLattice h_agrees h_over' h_cell' γ hX_le h_top' h_corank'
  have h_congruence : 1 ≤ ((2 / S.M : ℝ) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq D.complCols D.complementBasisChange * S.linkDiscSq D'.complCols D'.complementBasisChange) :=
    D.one_le_mul_linkDiscSq D' h_over h_over'
  have h_pos : 0 < S.congruenceScaledGauge j c c' γ := congruenceScaledGauge_pos h_over h_cell
  have h_pos' : 0 < S.congruenceScaledGauge j' c c' γ' := congruenceScaledGauge_pos h_over' h_cell'
  set d : ℝ := S.framePairSaturationIndex (S.translateByClassReps c c' γ) *
    discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ')
  set d' : ℝ := S.framePairSaturationIndex (S.translateByClassReps c c' γ') *
    discriminant (finrank E (commonLinkX₀Projection γ' γ)) (S.leftTermLatticeInCommonLink c c' γ' γ)
  have h_nonneg : 0 ≤ S.linkDiscSq D'.complCols D'.complementBasisChange := by
    rw [linkDiscSq]
    positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ (d * d' * X ^ 2) ^ 2 *
        (((2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
          (S.linkDiscSq D.complCols D.complementBasisChange * S.linkDiscSq D'.complCols D'.complementBasisChange)) :=
      le_mul_of_one_le_right (sq_nonneg _) h_congruence
    _ = ((2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
        ((d * X) ^ 2 * S.linkDiscSq D.complCols D.complementBasisChange *
          ((d' * X) ^ 2 * S.linkDiscSq D'.complCols D'.complementBasisChange)) := by ring
    _ ≤ ((2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
        (S.congruenceScaledGauge j c c' γ ^ 2 * S.congruenceScaledGauge j' c c' γ' ^ 2) := by
      gcongr
      exacts [D.discriminant_sq_mul_le, D'.discriminant_sq_mul_le]
    _ = _ := by ring

end PoincareMap.BesselSeriesData
