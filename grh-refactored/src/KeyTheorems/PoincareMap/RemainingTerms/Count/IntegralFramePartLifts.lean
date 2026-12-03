module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.FramePartMoves

/-!
# Orthogonal lifts of a lattice in the definite space

A linear lift adds an integral isotropic component divisible by the
level. The Gram products compare lifts, and the saturation of the
orthogonal space gives the complementary lattice.

## Relation to the literature

Source: new. Orthogonal lifts of a lattice in the definite space, part of the count of the remaining
terms, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E]

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-! ## Lifts of a lattice -/

/-- Let `L` be the lattice with the basis `y a`, where `y` is rational and `a` is adelic, let
`e_1, …, e_ϱ` be the basis of the isotropic space `A` and of the lattice `Λ ∩ A`, and let `M = S.M`.
The matrix `w` gives a linear map from `L` to `M (Λ ∩ A)`, namely `y t ↦ M ∑ e_i (w t)_i`, such that
each vector of `L` plus its image is orthogonal to the frame of `γ`.
The name `IsLift` referred to lifting each vector of `L` by its isotropic component. -/
structure IsIntegralOrthogonalLift {r : ℕ} (γ : S.G E) (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E))
    (w : Matrix (Fin 𝔰.ϱ) (Fin r) E) : Prop where
  /-- The map takes the basis `y a` into `M (Λ ∩ A)`. -/
  isIntMatrix : IsIntMatrix (Ô E) (finAdeleMatrix w * a.val)
  /-- The lifted vectors are orthogonal to the frame of `γ`. -/
  orthogonal : (framePartX₀ γ)ᴴ * y + (S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w) = 0

omit [HasPrimitiveRoot5040 E] in
/-- The lattice `L_γ = S.termLattice c c' γ` consists of the vectors `v` of `Λ ∩ X₀` such that some
vector of `v + M (Λ ∩ A)` is orthogonal to the frame of `γ`. If the lattice spanned by the columns
of `y a` lies in `L_γ`, then it has a rational lift: a linear map to `M (Λ ∩ A)`, given by a
rational matrix `w`, such that each vector plus its image is orthogonal to the frame of `γ`. -/
lemma exists_isIntegralOrthogonalLift {c c' : S.Classes} {γ : S.G E} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)}
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c c' γ) :
    ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsIntegralOrthogonalLift γ y a w := by
  -- By the definition of `L_γ`, each vector of the basis `y a` has a lift over the finite adeles.
  let lift : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) E := (S.M : E) • (isotropicRows (S.frameProducts γ))ᴴ
  obtain ⟨W, hW_int, hW⟩ : ∃ W : Matrix (Fin 𝔰.ϱ) (Fin r) (𝔸f E), IsIntMatrix (Ô E) W ∧
      finAdeleMatrix lift * W =
        (finAdeleMatrix (framePartX₀ γ))ᴴ * (finAdeleMatrix y * a.val) := by
    refine exists_isIntMatrix_mul_eq_of_col_mem fun k ↦ ?_
    have h_lift : finAdeleMatrix lift =
        S.ideleM • (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ := by
      ext b i
      simp [lift, Units.smul_def, ideleM_val]
    obtain ⟨-, h_mem⟩ := h_le (col_mem_colLattice k)
    rwa [frameGram_translateByClassReps, movedFrameMiddleCoords_translateByClassReps_mul_classCoordX₀,
      ← colLattice_smul, ← h_lift] at h_mem
  -- The lifts solve a rational linear system, so there is a rational one near `-W a⁻¹`.
  obtain ⟨w, hw_int, hw⟩ : ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E,
      IsIntMatrix (Ô E) (finAdeleMatrix w * a.val) ∧ lift * w = -((framePartX₀ γ)ᴴ * y) := by
    refine withNumberedIntegralBasis (E := E) fun _ basis ↦ ?_
    refine exists_rationalSolutionNear basis (U := {s | IsIntMatrix (Ô E) (s * a.val)})
      (isOpen_Ô.matrix.preimage (by fun_prop)) (s := -(W * a⁻¹.val))
      (by simpa [Matrix.mul_assoc] using hW_int.neg) ?_
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hW]
    simp [Matrix.mul_assoc, finAdeleMatrix_conjTranspose, Matrix.map_neg]
  exact ⟨w, hw_int, by rw [← Matrix.smul_mul, hw, add_neg_cancel]⟩

/-- Let `E` contain a primitive 5040th root of unity. Let `L ⊆ Λ ∩ X₀` have the basis `B = y a`,
where `Λ` is the lattice of the class `c` and the columns of `y` are independent. The lattice
spanned by the rows of `Bᴴ B` has the index `(disc L) ^ 2` in the integral rows: this is the index
of `L` in its dual. -/
lemma submoduleIndex_gram_eq_discriminant_sq {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * (finAdeleMatrix y * a.val)) :=
    colLattice_le_preimageLattice_iff.1 h_le
  exact submoduleIndex_colLattice_gram_transpose hy a
    (isIntMatrix_conjTranspose_mul_of_classCoordX₀ h_int h_int)

/-- The matrix `y (yᴴ y)⁻¹ wᴴ`, whose columns have Gram products `w` with the columns of
`y` when `yᴴ y` is invertible.
The name `rowProductVectors` referred to the rows of prescribed products in `w`. -/
noncomputable def vectorsWithGramProducts {r : ℕ} (y : Matrix 𝔰.κ (Fin r) E)
    (w : Matrix (Fin 𝔰.ϱ) (Fin r) E) : Matrix 𝔰.κ (Fin 𝔰.ϱ) E :=
  y * (yᴴ * y)⁻¹ * wᴴ

omit [HasPrimitiveRoot5040 E] in
/-- Let `Λ` be the lattice of the class `c`, and let `L ⊆ Λ ∩ X₀` have the basis `m = y a`, where
the columns of the rational matrix `y` are independent. Let `w` be a rational matrix such that each
row of `w a` is an integral combination of the rows of the Gram matrix `mᴴ m`; that is, the map
`y t ↦ w t` is given by products with vectors of `L` over the finite adeles. Then it is given by the
products with a row `η` of rational vectors of `Λ ∩ X₀`. -/
lemma vectorsWithGramProducts_spec {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} {w : Matrix (Fin 𝔰.ϱ) (Fin r) E} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_rows : ∀ i : Fin 𝔰.ϱ, (finAdeleMatrix w * a.val) i ∈
      colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix (vectorsWithGramProducts y w)) ∧
      (vectorsWithGramProducts y w)ᴴ * y = w := by
  -- The row `η = y (yᴴ y)⁻¹ wᴴ` is rational and has the products `w`. If `w a = tᴴ mᴴ m` with `t`
  -- integral, then `η = m t` over the finite adeles, so `η` lies in `L`.
  let m : Matrix 𝔰.κ (Fin r) (𝔸f E) := finAdeleMatrix y * a.val
  have h_unit : IsUnit (yᴴ * y).det := (det_gram_ne_zero hy).isUnit
  obtain ⟨T, hT_int, hT⟩ : ∃ T : Matrix (Fin r) (Fin 𝔰.ϱ) (𝔸f E),
      IsIntMatrix (Ô E) T ∧ (mᴴ * m)ᵀ * T = (finAdeleMatrix w * a.val)ᵀ :=
    exists_isIntMatrix_mul_eq_of_col_mem h_rows
  let t : Matrix (Fin r) (Fin 𝔰.ϱ) (𝔸f E) := Tᵀᴴ
  have h_products : finAdeleMatrix w = (m * t)ᴴ * finAdeleMatrix y := by
    refine a.val.mul_left_inj_of_invertible.1 ?_
    rw [← transpose_transpose (finAdeleMatrix w * a.val), ← hT, transpose_mul, transpose_transpose,
      conjTranspose_mul m, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc]
  let η := vectorsWithGramProducts y w
  have h_adelic : finAdeleMatrix η = m * t :=
    calc finAdeleMatrix η
        = finAdeleMatrix (y * (yᴴ * y)⁻¹) * ((finAdeleMatrix y)ᴴ * (m * t)) := by
          change finAdeleMatrix (vectorsWithGramProducts y w) = _
          rw [vectorsWithGramProducts, finAdeleMatrix_mul, finAdeleMatrix_conjTranspose w, h_products,
            conjTranspose_mul,
            conjTranspose_conjTranspose]
      _ = finAdeleMatrix (y * ((yᴴ * y)⁻¹ * (yᴴ * y))) * a.val * t := by
        -- regroup, as `m = y a`
        simp only [m, Matrix.map_mul, finAdeleMatrix_conjTranspose, Matrix.mul_assoc]
      _ = m * t := by rw [nonsing_inv_mul _ h_unit, Matrix.mul_one]
  change IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧ ηᴴ * y = w
  constructor
  · rw [h_adelic, ← Matrix.mul_assoc]
    exact (colLattice_le_preimageLattice_iff.1 h_le).mul hT_int.transpose.conjTranspose
  · simp [η, vectorsWithGramProducts, conjTranspose_nonsing_inv, Matrix.mul_assoc, nonsing_inv_mul _ h_unit]

/-- Let `L ⊆ Λ ∩ X₀` have the basis `m = y a`, with `Λ` the lattice of the class `c` and the columns
of `y` independent. Let `M = S.M` be the congruence level, let `Ξ₀` be the first `ϱ` rows of the
matrix of products of the standard frame with its image under `γ`, and write `F(γ) = framePartX₀ γ`
for the coordinates in `X₀` of that image. Let `w` be a lift of `L` for `γ`: the matrix `w a` is
integral and `F(γ)ᴴ y + M Ξ₀ᴴ w = 0`. Let each row of `w' a - w a` be an integral combination of the
rows of `mᴴ m`. Then `F(u γ)ᴴ y = -M Ξ₀ᴴ w'` for some move `u ∈ S.classUnipotent₀ c`. -/
lemma IsIntegralOrthogonalLift.exists_conjTranspose_framePartX₀_mul_eq_neg {c : S.Classes} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {γ : S.G E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsIntegralOrthogonalLift γ y a w) (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_congr : ∀ i : Fin 𝔰.ϱ, (finAdeleMatrix w' * a.val) i - (finAdeleMatrix w * a.val) i ∈
      colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * γ))ᴴ * y = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w')) := by
  have h_sub : finAdeleMatrix (w' - w) = finAdeleMatrix w' - finAdeleMatrix w :=
    Matrix.map_sub _ (map_sub (algebraMap E (𝔸f E))) w' w
  let η := vectorsWithGramProducts y (w' - w)
  obtain ⟨hη, h_product⟩ :
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧ ηᴴ * y = w' - w := by
    refine vectorsWithGramProducts_spec hy h_le fun i ↦ ?_
    rw [h_sub, Matrix.sub_mul]
    exact h_congr i
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let u := S.eichlerElementOfX₀Columns η hζ.toInteger hζ.toInteger_isPrimitiveRoot
  obtain ⟨hu, h_moved⟩ := eichlerElementOfX₀Columns_spec c hζ.toInteger hζ.toInteger_isPrimitiveRoot hη
  change ∀ γ : S.G E,
    framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ)) at h_moved
  have h_orth : (framePartX₀ γ)ᴴ * y = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w)) :=
    eq_neg_of_add_eq_zero_left hw.orthogonal
  refine ⟨u, hu, ?_⟩
  calc (framePartX₀ (u * γ))ᴴ * y
      = (framePartX₀ γ)ᴴ * y - (S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * (ηᴴ * y)) := by
        simp [h_moved, Matrix.sub_mul, Matrix.mul_assoc]
    _ = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w')) := by
        rw [h_orth, h_product, Matrix.mul_sub, smul_sub]
        abel

/-! ## The lattice orthogonal to `L` -/

/-- The lattice `P = Λ ∩ X₀ ∩ L^⊥`, where `Λ` is the lattice of the class `c` and the columns of `y`
span the same space as `L`. -/
noncomputable def complementLattice (S : BesselSeriesData E 𝔰) {r : ℕ} (c : S.Classes)
    (y : Matrix 𝔰.κ (Fin r) E) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (LinearMap.ker yᴴ.mulVecLin)

omit [HasPrimitiveRoot5040 E] in
/-- Let `Λ` be the lattice of the class `c`. A rational vector of `Λ ∩ X₀` that is orthogonal to the
columns of `y` lies in the lattice `P = complementLattice c y`. -/
lemma coe_mem_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E} {v : 𝔰.κ → E}
    (h_orthogonal : yᴴ *ᵥ v = 0) (hv : ((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c) :
    ((↑) : E → 𝔸f E) ∘ v ∈ S.complementLattice c y :=
  coe_mem_saturatedLattice (S.gram_classCoordX₀ c) h_orthogonal hv

/-- Let `Λ` be the lattice of the class `c`, and let `P` be the lattice of the vectors of `Λ ∩ X₀`
orthogonal to the columns of `y`. If these `r` columns are independent and `r + l = k`, then `P` has
the rank `l`: for a finite idele `d` in `Ô`, the index of `d P` in `P` is `[d] ^ l`, where `[d]` is
the generalised index. -/
lemma submoduleIndex_smul_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {l : ℕ} (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • S.complementLattice c y) (S.complementLattice c y) : ℝ) =
      genIndex d.val ^ l := by
  rw [complementLattice, submoduleIndex_smul_saturatedLattice _ _ hd,
    finrank_ker_conjTranspose h_rank hy]

end PoincareMap.BesselSeriesData
