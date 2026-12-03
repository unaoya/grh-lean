module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.SharedFrameCoordinates

/-!
# Moving near frames within the level subgroup

The Gram identity gives a skew-Hermitian equation for the difference
between two frames with matching common vectors. A solution respecting
the frame modulus produces a unipotent move at the required level.

## Relation to the literature

Source: new. Moving near frames within the level subgroup, part of the count of the remaining terms,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

/-!
## Moving frames by the unipotent group of the level

Take two frames with the same integral matrix of products, with nonzero leading minor, and the same
shared vectors. If they agree outside the isotropic space and are congruent modulo `frameModulus`,
they are carried to one another by a move, that is, a unipotent element of level `M` that fixes the
standard frame.
-/

section FrameCount

open Matrix Finset Fin Pointwise

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section Skew

variable {R m n : Type} [CommRing R] [StarRing R] [Fintype m] [Fintype n]

/-- The matrix `σ = δ̄ μ α - δ (μ α)ᴴ - αᴴ Pᴴ μ α`, a skew-hermitian solution of `σ P = δ δ̄ μ` when
`Pᴴ μ` is skew-hermitian and `μ α P = δ μ`. Under these hypotheses, if `δ` is invertible and
`δ⁻¹ μ α`, `δ⁻¹ P α` have the blocks `(μ₁, 0; μ₂, 0)`, `(1, 0; θ, 0)`, then `σ` is `δ δ̄` times the
block matrix `(μ₁ + μ₂ᴴ θ, -μ₂ᴴ; μ₂, 0)`. -/
def skewSolution (P μ : Matrix m n R) (α : Matrix n m R) (δ : R) : Matrix m m R :=
  star δ • (μ * α) - δ • (μ * α)ᴴ - αᴴ * (Pᴴ * μ) * α

variable {P μ : Matrix m n R} {α : Matrix n m R} {δ : R}

/-- If `Pᴴ μ` is skew-hermitian, so is `skewSolution P μ α δ`. -/
lemma conjTranspose_skewSolution (h_gram : μᴴ * P = -(Pᴴ * μ)) :
    (skewSolution P μ α δ)ᴴ = -skewSolution P μ α δ := by
  simp only [skewSolution, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, star_star, h_gram, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pᴴ]
  abel

/-- If `Pᴴ μ` is skew-hermitian and `μ α P = δ μ`, then `σ = skewSolution P μ α δ` solves
`σ P = δ δ̄ μ`: the first term gives `δ δ̄ μ` and the other two cancel. -/
lemma skewSolution_mul (h_gram : μᴴ * P = -(Pᴴ * μ)) (h_solve : μ * α * P = δ • μ) :
    skewSolution P μ α δ * P = (δ * star δ) • μ := by
  have h_third : αᴴ * (Pᴴ * μ) * α * P = δ • (αᴴ * (Pᴴ * μ)) := by
    simp only [← Matrix.mul_smul, ← h_solve, Matrix.mul_assoc]
  rw [skewSolution, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, h_solve,
    h_third, conjTranspose_mul, Matrix.mul_assoc αᴴ, h_gram, Matrix.mul_neg, smul_neg, smul_smul,
    mul_comm, sub_neg_eq_add, add_sub_cancel_right]

/-- If `P`, `μ`, `α` and `δ` have entries in a subring `O` stable under the involution, so has
`skewSolution P μ α δ`. -/
lemma isIntMatrix_skewSolution {O : Subring R} [IsStarStable O] (hP : IsIntMatrix O P)
    (hμ : IsIntMatrix O μ) (hα : IsIntMatrix O α) (hδ : δ ∈ O) :
    IsIntMatrix O (skewSolution P μ α δ) := by
  classical
  have hμα : IsIntMatrix O (μ * α) := hμ.mul hα
  have h_third : IsIntMatrix O (αᴴ * (Pᴴ * μ) * α) :=
    (hα.conjTranspose.mul (hP.conjTranspose.mul hμ)).mul hα
  exact ((hμα.smul (IsStarStable.star_mem hδ)).sub (hμα.conjTranspose.smul hδ)).sub h_third

end Skew

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-- The modulus `M * det (Y * Yᴴ)` for frames with the products `Z`, where `M = S.M` is the product
of the two level primes and `Y` consists of the first `j` rows of `Z` completed by rows of `1`. -/
noncomputable def frameModulus (S : BesselSeriesData E 𝔰) (j : Fin (𝔰.ϱ + 2))
    (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E) : E :=
  S.M • (paddedLeadingRows j Z * (paddedLeadingRows j Z)ᴴ).det

variable {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}

/-- The elements of `E` that are integral at every finite place, the preimage of the ring `Ô E` of
integral finite adeles, form a subring stable under conjugation. -/
lemma isStarStable_comap_Ô [HasPrimitiveRoot5040 E] :
    IsStarStable ((Ô E).comap (algebraMap E (𝔸f E))) :=
  ⟨fun hx ↦ by simpa using star_mem_Ô hx⟩

/-- The modulus `S.frameModulus j Z`, which is `M * det (Y * Yᴴ)` with `M = S.M` and `Y` the first
`j` rows of `Z` completed by rows of `1`, is nonzero if `leadingMinor Z j`, which is `det Y`, is
nonzero. -/
lemma frameModulus_ne_zero (h_minor : leadingMinor Z j ≠ 0) : S.frameModulus j Z ≠ 0 := by
  simp [frameModulus, h_minor, S.levelPrime_prime_and_ne, Nat.Prime.ne_zero]

/-- If the entries of `Z` are algebraic integers, then its first `j` rows completed by rows of `1`
have entries that are integral at every finite place. -/
lemma isIntMatrix_paddedLeadingRows [HasPrimitiveRoot5040 E] {𝔰 : Shape} {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (Z a b)) :
    IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E))) (paddedLeadingRows j Z) := by
  simp [IsIntMatrix, paddedLeadingRows, ite_mem, hZ]

/-- Let `Y` be the first `j` rows of `Z` completed by rows of `1`, and let `P = isotropicRows Z` be
the first `ϱ` rows of `Z`. If the last column and the columns `k ≥ j` of `η` vanish, then `η Y` is
the product of the first `ϱ` columns of `η` with `P`, as the other rows of `Y` are rows of `P`. -/
lemma mul_paddedLeadingRows_eq_submatrix_mul_isotropicRows {R m : Type} [CommRing R] {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R} {η : Matrix m (Fin (𝔰.ϱ + 1)) R}
    (h_zero : ∀ (i : m) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val ∨ k = 𝔰.top → η i k = 0) :
    η * paddedLeadingRows j Z = η.submatrix id Fin.castSucc * isotropicRows Z := by
  ext i b
  rw [mul_apply, Fin.sum_univ_castSucc, h_zero i _ (.inr rfl), zero_mul, add_zero, mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.val < j.val
  · simp [paddedLeadingRows, isotropicRows, hk]
  · simp [h_zero i k.castSucc (.inl (not_lt.1 hk))]

/-- Let `Y` be the first `j` rows of `Z` completed by rows of `1`, let `P = isotropicRows Z` be the
first `ϱ` rows of `Z` and `α` the first `ϱ` columns of `adj Y`. If the last column and the columns
`k ≥ j` of `X adj Y` vanish, then `X α P = det Y • X`, as the other rows of `Y` are rows of `P`. -/
lemma mul_adjugate_mul_isotropicRows {E : Type} [Field E] {𝔰 : Shape} {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (h_zero : ∀ (i : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val ∨ k = 𝔰.top →
      (X * (paddedLeadingRows j Z).adjugate) i k = 0) :
    X * (paddedLeadingRows j Z).adjugate.submatrix id castSucc * isotropicRows Z =
      (paddedLeadingRows j Z).det • X := by
  calc _ = X * (paddedLeadingRows j Z).adjugate * paddedLeadingRows j Z :=
        (mul_paddedLeadingRows_eq_submatrix_mul_isotropicRows h_zero).symm
    _ = _ := by rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]

/-- At the top cell rank `j = ϱ + 1`, with `paddedLeadingRows j Z = Z`, let `P = isotropicRows Z` be the
first `ϱ` rows of the invertible matrix `Z` over the CM field `E`. If `Pᴴ μ` is skew-hermitian for
the complex conjugation of `E`, then `μ` kills the last column of `adj Z`: so does `P`, and `Pᴴ` is
injective. -/
lemma mulVec_adjugate_top_eq_zero (hj : 𝔰.ϱ < j.val) (h_minor : leadingMinor Z j ≠ 0)
    {μ : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
      (h_gram : μᴴ * isotropicRows Z = -((isotropicRows Z)ᴴ * μ)) :
    μ *ᵥ (paddedLeadingRows j Z).adjugate.col 𝔰.top = 0 := by
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j Z with hY
  set P : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E := isotropicRows Z with hP_def
  let α : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) E := Y.adjugate.submatrix id castSucc
  have hP_adj (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
      (P * Y.adjugate) a b = if a.castSucc = b then Y.det else 0 :=
    calc (P * Y.adjugate) a b = (Y * Y.adjugate) a.castSucc b := by
          simp [hP_def, hY, mul_apply, paddedLeadingRows, a.is_lt.trans hj]
      _ = _ := by simp [mul_adjugate, one_apply]
  have h_last : P *ᵥ Y.adjugate.col 𝔰.top = 0 := by
    ext a
    exact (hP_adj a 𝔰.top).trans (ite_eq_right (castSucc_lt_last a).ne)
  have hPα : P * α = Y.det • 1 := by
    ext a b
    exact (hP_adj a b.castSucc).trans (by simp [one_apply])
  have h_kill : (Pᴴ * μ) *ᵥ Y.adjugate.col 𝔰.top = 0 := by
    rw [← neg_eq_zero, ← neg_mulVec, ← h_gram, ← mulVec_mulVec, h_last, mulVec_zero]
  have h_det : star Y.det ≠ 0 := by simpa [hY] using h_minor
  have h_smul : star Y.det • μ *ᵥ Y.adjugate.col 𝔰.top = 0 :=
    calc _ = ((P * α)ᴴ * μ) *ᵥ Y.adjugate.col 𝔰.top := by simp [hPα, smul_mulVec]
      _ = αᴴ *ᵥ (Pᴴ * μ) *ᵥ Y.adjugate.col 𝔰.top := by
        rw [conjTranspose_mul, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [h_kill, mulVec_zero]
  exact (smul_eq_zero_iff_right h_det).1 h_smul

/-- The products of the isotropic vectors `e₁, …, e_ϱ` (the columns of `inclMatrix E Sum.inl`) with
the frame `γ f` for the Gram matrix `S.ratGram` are the first `ϱ` rows of `S.frameProducts γ`. -/
lemma inclMatrix_conjTranspose_mul_frameImage (γ : S.G E) :
    (inclMatrix E (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex))ᴴ * S.ratGram * frameImage γ.val.val =
      isotropicRows (S.frameProducts γ) := by
  ext a b
  simp [inclMatrix, splitGram, frameGram, mul_apply, one_apply]

/-- Let `γ` and `γ'` be in the unitary group `S.G E`, with underlying matrices `γ.val.val` and
`γ'.val.val`. Let the frame of `γ'` be that of `γ` with `ξ` added to the first block of rows, and
let `P` be the first `ϱ` rows of `S.frameProducts γ`. Then `Pᴴ ξ` is skew-hermitian for the complex
conjugation of the CM field `E`, as both frames have the same Gram matrix. -/
lemma conjTranspose_mul_isotropicRows_eq_neg {γ γ' : S.G E} {ξ : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (h_add : frameImage γ'.val.val = frameImage γ.val.val + fromRows ξ 0) :
    ξᴴ * isotropicRows (S.frameProducts γ) = -((isotropicRows (S.frameProducts γ))ᴴ * ξ) := by
  set F : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E := frameImage γ.val.val with hF
  set D : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E := fromRows ξ 0 with hD
  have h_gram : (F + D)ᴴ * S.ratGram * (F + D) = Fᴴ * S.ratGram * F := by
    have h_unitary : γ'.val.valᴴ * S.ratGram * γ'.val.val = γ.val.valᴴ * S.ratGram * γ.val.val :=
      γ'.prop.trans γ.prop.symm
    rw [← h_add]
    exact congrArg (submatrix · 𝔰.besselFrame 𝔰.besselFrame) h_unitary
  have h_left : Dᴴ * S.ratGram * F = ξᴴ * isotropicRows (S.frameProducts γ) := by
    ext
    simp [hD, hF, mul_apply, splitGram, frameGram, one_apply]
  have h_right : Fᴴ * S.ratGram * D = (isotropicRows (S.frameProducts γ))ᴴ * ξ := by
    ext
    simp [hD, hF, mul_apply, splitGram, frameGram, one_apply, apply_ite star]
  have h_isotropic : Dᴴ * S.ratGram * D = 0 := by
    ext
    simp [hD, mul_apply, splitGram]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h_left,
    h_right, h_isotropic, add_zero, add_assoc, add_eq_left] at h_gram
  exact eq_neg_of_add_eq_zero_right h_gram

/-- Let `γ` and `γ'` have the same matrix of products `S.frameProducts` and the same shared vectors
`S.sharedIsotropicCoords j`. Here `Y = paddedLeadingRows j (S.frameProducts γ)` is the first `j` rows of the
matrix of products completed by rows of `1`. Let `ξ` be the first block of rows (`toRows₁`) of
`frameImage γ' - frameImage γ`, the difference of the images `γ' f`, `γ f` of the frame. Then the
columns `k ≥ j` of `ξ adj Y` vanish. -/
lemma frameImage_sub_mul_adjugate_apply_eq_zero {γ γ' : S.G E}
    (hZ : S.frameProducts γ' = S.frameProducts γ)
    (h_shared : S.sharedIsotropicCoords j γ' = S.sharedIsotropicCoords j γ) (i : Fin 𝔰.ϱ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val) :
    ((frameImage γ'.val.val - frameImage γ.val.val).toRows₁ *
      (paddedLeadingRows j (S.frameProducts γ)).adjugate) i k = 0 := by
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j (S.frameProducts γ)
  change ((frameImage γ'.val.val - frameImage γ.val.val) * Y.adjugate) (.inl i) k = 0
  rw [Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero]
  simpa only [sharedIsotropicCoords, of_apply, ite_eq_left hk, hZ] using congrFun₂ h_shared i k

/-- The matrix `1 + M X σ Xᴴ J` adds a term to the isotropic rows, where `X` includes
the isotropic subspace and `J = S.ratGram`. If `σ` is skew-Hermitian,
`frameRowShearMatrix_isometry` shows that this matrix preserves `J`. -/
noncomputable def frameRowShearMatrix (S : BesselSeriesData E 𝔰) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex E :=
  let x : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := inclMatrix E Sum.inl
  1 + (S.M : E) • (x * σ * (xᴴ * S.ratGram))

lemma frameRowShearMatrix_isometry (S : BesselSeriesData E 𝔰) {σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E}
    (h_skew : σᴴ = -σ) :
    (S.frameRowShearMatrix σ)ᴴ * S.ratGram * S.frameRowShearMatrix σ = S.ratGram := by
  let x : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := inclMatrix E Sum.inl
  have hxx : xᴴ * S.ratGram * x = 0 := by
    ext b b'
    simp [x, splitGram, Matrix.mul_apply, Matrix.one_apply]
  let τ : E := S.M / 2
  have hτ : τ + star τ = (S.M : E) := by
    simp [τ, div_eq_mul_inv]; ring
  simpa [frameRowShearMatrix, x, Matrix.mul_assoc] using
    (conjTranspose_eichler_mul_mul (J := S.ratGram) Floors.IsHermitianUnit.conjTranspose_eq
      (x := x) (u := 0) (g := (S.M : E)) (by simp) hxx h_skew (by simp) hτ)

/-- The unitary skew shear on the first block of rows. -/
noncomputable def frameRowShear (S : BesselSeriesData E 𝔰) {σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E}
    (h_skew : σᴴ = -σ) : S.G E :=
  U.of Floors.IsHermitianUnit.isUnit (S.frameRowShearMatrix σ) (S.frameRowShearMatrix_isometry h_skew)

/-- Let `S` satisfy the standing hypotheses `S.HasLevelAndSizeBounds` on the level and the sizes. Let `σ` be
a skew-hermitian matrix over `E` that is integral at every finite place, and let `P` be the first
`ϱ` rows of `S.frameProducts γ`. Then an element of `S.classUnipotent₀ c`, the unipotent group of
level `M` fixing the standard frame `f`, adds `M σ P` to the first block of rows of
`γ f = frameImage γ`. Here `M = S.M` is the product of the two level primes. -/
lemma frameRowShear_spec [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    (c : S.Classes) (γ : S.G E) {σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E} (h_skew : σᴴ = -σ)
    (h_int : IsIntMatrix (Ô E) (finAdeleMatrix σ)) :
    let r := S.frameRowShear h_skew
    r ∈ S.classUnipotent₀ c ∧ frameImage (r * γ).val.val =
      frameImage γ.val.val + fromRows (S.M • (σ * isotropicRows (S.frameProducts γ))) 0 := by
  let x : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := inclMatrix E Sum.inl
  let r := S.frameRowShear h_skew
  have hr_eq : r.val.val = 1 + (S.M : E) • (x * σ * (xᴴ * S.ratGram)) := rfl
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let u := S.classEichlerElement id 0 σ hζ.toInteger hζ.toInteger_isPrimitiveRoot (by simp) h_skew
  obtain ⟨-, hu, hu_eq⟩ := S.classEichlerElement_spec hζ.toInteger hζ.toInteger_isPrimitiveRoot
    c id 0 σ (x := x) (by simp) h_skew (by simp [IsIntMatrix]) h_int rfl
  have h_eq : r = u := Subtype.ext <| Units.ext <| by
    rw [hr_eq]
    simpa [u, classEichlerCorrection, Matrix.mul_assoc] using hu_eq.symm
  have hr_mem : r ∈ S.classUnipotent₀ c := h_eq.symm ▸ hu (by simp)
  have h_incl (A : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E) : x * A = fromRows A 0 := by
    ext (a | i) b <;> simp [x, Matrix.mul_apply, Matrix.one_apply]
  exact ⟨hr_mem, by rw [frameImage_mul, hr_eq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_assoc, inclMatrix_conjTranspose_mul_frameImage, Matrix.mul_assoc, ← Matrix.mul_smul, ← Nat.cast_smul_eq_nsmul E,
    h_incl]⟩

/-- Let `S` satisfy the standing hypotheses `S.HasLevelAndSizeBounds` on the level and the sizes. Let `γ` and
`γ'` have the same integral matrix of products `Z = S.frameProducts γ` with nonzero leading minor of
order `j`, and the same shared vectors `S.sharedIsotropicCoords j`. Let `Y` be the first `j` rows of `Z`
completed by rows of `1`. If the two frames agree outside the isotropic space and differ there by
`S.frameModulus j Z = M det (Y Yᴴ)` times an integral matrix `X`, then a move, an element of the
unipotent group `S.classUnipotent₀ c` of level `M = S.M` fixing the standard frame, carries the
frame of `γ` to that of `γ'`. -/
lemma exists_mem_classUnipotent₀_frameImage_mul_eq [HasPrimitiveRoot5040 E] {𝔰 : Shape}
    {S : BesselSeriesData E 𝔰} {j : Fin (𝔰.ϱ + 2)} [S.HasLevelAndSizeBounds] {γ γ' : S.G E} (c : S.Classes)
    (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_minor : leadingMinor (S.frameProducts γ) j ≠ 0)
    (h_shared : S.sharedIsotropicCoords j γ' = S.sharedIsotropicCoords j γ)
    (h_rows : ∀ (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)),
      γ'.val (.inr i) (𝔰.besselFrame a) = γ.val (.inr i) (𝔰.besselFrame a))
    {X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (hX : IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E))) X)
    (h_diff : (frameImage γ'.val.val - frameImage γ.val.val).toRows₁ =
      S.frameModulus j (S.frameProducts γ) • X) :
    ∃ r ∈ S.classUnipotent₀ c, frameImage (r * γ).val.val = frameImage γ'.val.val := by
  -- With `P` the first `ϱ` rows of `Z`, we find an integral skew-hermitian `σ` such that `M σ P` is
  -- the difference of the frames; the move with the matrix `σ` joins the two frames.
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have hO : IsStarStable O := isStarStable_comap_Ô
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeadingRows j (S.frameProducts γ)
  set P : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E := isotropicRows (S.frameProducts γ)
  let α : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) E := Y.adjugate.submatrix id castSucc
  have h_modulus : S.frameModulus j (S.frameProducts γ) ≠ 0 := frameModulus_ne_zero h_minor
  have h_add : frameImage γ'.val.val =
      frameImage γ.val.val + fromRows (S.frameModulus j (S.frameProducts γ) • X) 0 := by
    rw [← h_diff]
    ext (a | i) b <;> simp [h_rows]
  have h_gram : Xᴴ * P = -(Pᴴ * X) := by
    have h_real : star (S.frameModulus j (S.frameProducts γ)) =
        S.frameModulus j (S.frameProducts γ) := by simp [frameModulus, mul_comm]
    have h_skew : (S.frameModulus j (S.frameProducts γ) • X)ᴴ * P =
        -(Pᴴ * (S.frameModulus j (S.frameProducts γ) • X)) :=
          conjTranspose_mul_isotropicRows_eq_neg h_add
    rw [conjTranspose_smul, h_real, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg] at h_skew
    exact smul_right_injective _ h_modulus h_skew
  -- The columns `k ≥ j` of `X adj Y` vanish, as the shared vectors agree. At the top cell rank the
  -- last column vanishes too.
  have h_solve : X * α * P = Y.det • X := by
    refine mul_adjugate_mul_isotropicRows fun i k hk ↦ ?_
    obtain hj | hj := le_or_gt j.val k.val
    · have h_zero : ((S.frameModulus j (S.frameProducts γ) • X) * Y.adjugate) i k = 0 := by
        rw [← h_diff]
        exact frameImage_sub_mul_adjugate_apply_eq_zero hZ h_shared i hj
      rwa [Matrix.smul_mul, Matrix.smul_apply, smul_eq_zero_iff_right h_modulus] at h_zero
    · obtain rfl : k = 𝔰.top := hk.resolve_left hj.not_ge
      exact congrFun (mulVec_adjugate_top_eq_zero hj h_minor h_gram) i
  have hY : IsIntMatrix O Y := isIntMatrix_paddedLeadingRows hZ_int
  have hP : IsIntMatrix O P := fun a b ↦ algebraMap_mem_Ô.2 (hZ_int a.castSucc b)
  have hσ_int : IsIntMatrix O (skewSolution P X α Y.det) :=
    isIntMatrix_skewSolution hP hX (fun a b ↦ hY.adjugate a b.castSucc) hY.det_mem
  have hσ_solves : S.M • (skewSolution P X α Y.det * P) =
      S.frameModulus j (S.frameProducts γ) • X := by
    rw [skewSolution_mul h_gram h_solve, frameModulus, det_mul, det_conjTranspose, smul_assoc]
  have hσ_skew : (skewSolution P X α Y.det)ᴴ = -skewSolution P X α Y.det :=
    conjTranspose_skewSolution h_gram
  let r := S.frameRowShear hσ_skew
  obtain ⟨hr_mem, hr_move⟩ := frameRowShear_spec c γ hσ_skew hσ_int
  change frameImage (r * γ).val.val =
    frameImage γ.val.val + fromRows (S.M • (skewSolution P X α Y.det * P)) 0 at hr_move
  exact ⟨r, hr_mem, by rw [hr_move, hσ_solves, h_add]⟩

end PoincareMap.BesselSeriesData

end FrameCount
