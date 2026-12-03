module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.AdelicLatticeCalculations
public import KeyTheorems.PoincareMap.RemainingTerms.Count.FrameCount

/-!
# Moving the coordinates of a frame in the definite space

The `X₀` coordinates of a moved frame change by a multiple of its
isotropic rows under an Eichler element at the level.

## Relation to the literature

Source: new. Moving the definite coordinates of a frame, part of the count of the remaining terms,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E]

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-! ## The part in `X₀` of a frame, and moves -/

/-- The part in `X₀` of the frame of `γ`: the coordinates at the indices `𝔰.κ` of the images of the
frame vectors. -/
def framePartX₀ (γ : S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (movedFrameMiddleCoords γ.val.val).toRows₁

omit [HasPrimitiveRoot5040 E] in
/-- The product of an isotropic frame vector with the image of a frame vector is the coordinate of
the image at the dual isotropic vector. -/
lemma frameProducts_castSucc_apply (γ : S.G E) (i : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ i.castSucc a = γ.val.val (.inr (.inr i)) (𝔰.besselFrame a) := by
  simp [frameGram, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- The product of `z` with the image of a frame vector is `-N` times the coordinate of the image
along `z`. -/
lemma frameProducts_top_apply (γ : S.G E) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ 𝔰.top a = -(S.N : E) * γ.val.val 𝔰.z (𝔰.besselFrame a) := by
  simp [frameGram, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Two frames with the same products and the same part in `X₀` agree outside the isotropic
space. -/
lemma apply_inr_besselFrame_eq {γ γ' : S.G E} (hZ : S.frameProducts γ' = S.frameProducts γ)
    (h_part : framePartX₀ γ' = framePartX₀ γ) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    γ'.val (.inr i) (𝔰.besselFrame a) = γ.val (.inr i) (𝔰.besselFrame a) := by
  rcases i with (i | i) | i
  · exact congrFun₂ h_part i a
  · simpa [frameProducts_top_apply, S.N_prime.ne_zero] using congrFun₂ hZ 𝔰.top a
  · simpa [frameProducts_castSucc_apply] using congrFun₂ hZ i.castSucc a

/-- The Eichler element obtained by placing the columns `η` in the definite summand.
The name `framePartX₀Move` referred to its action on the `X₀)-part of the frame. -/
noncomputable def eichlerElementOfX₀Columns (S : BesselSeriesData E 𝔰) (η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E)
    (ζ : 𝓞 E) (hζ : IsPrimitiveRoot ζ 5040) : S.G E :=
  let v : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := fromRows 0 ((η.fromRows 0).fromRows 0)
  S.classEichlerElement id v 0 ζ hζ (by simp [v]) (by simp)

omit [HasPrimitiveRoot5040 E] in
/-- The Eichler move fixes the frame and subtracts the indicated product on the definite summand. -/
lemma eichlerElementOfX₀Columns_spec (c : S.Classes) {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (ζ : 𝓞 E) (hζ : IsPrimitiveRoot ζ 5040)
    (hη : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η)) :
    let u := S.eichlerElementOfX₀Columns η ζ hζ
    u ∈ S.classUnipotent₀ c ∧ ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) •
        (η * isotropicRows (S.frameProducts γ)) := by
  -- The Eichler map made from `η` fixes the standard frame, as `η` is orthogonal to it.
  let v : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := fromRows 0 ((η.fromRows 0).fromRows 0)
  let x : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := inclMatrix E Sum.inl
  have hv_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix v) := by
    simpa [v, classCoord_eq_fromBlocks, IsIntMatrix, mul_apply] using hη
  have hv_frame (b : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
      (vᴴ * S.ratGram) b (𝔰.besselFrame a) = 0 := by
    cases a using Fin.lastCases <;> simp [v, Shape.Form.splitGram, Shape.middleGram, mul_apply]
  have hzero : ∀ (a : Fin 𝔰.ϱ) (b b' : Fin 𝔰.ϱ), a ≤ id b' → v (eStar a) b = 0 := by simp [v]
  let u := S.eichlerElementOfX₀Columns η ζ hζ
  obtain ⟨-, hu, hu_eq⟩ :=
    S.classEichlerElement_spec ζ hζ c id v 0 hzero (by simp) hv_int
      (x := x) (by simp [IsIntMatrix]) rfl
  refine ⟨hu hv_frame, fun γ ↦ Matrix.ext fun i b ↦ ?_⟩
  -- In the coordinates of `X₀` the rows of `x` vanish, and those of `v` are those of `η`.
  change (u.val.val * frameImage γ.val.val) (𝔰.indexX₀ i) b =
    (framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ))) i b
  have h_products :
      xᴴ * (S.ratGram * frameImage γ.val.val) = isotropicRows (S.frameProducts γ) := by
    rw [← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_frameImage]
  change u.val.val = _ at hu_eq
  simp only [hu_eq, classEichlerCorrection, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.one_mul, h_products]
  simp [x, v, framePartX₀, movedFrameMiddleCoords, mul_apply, sub_eq_add_neg]

omit [HasPrimitiveRoot5040 E] in
/-- The middle part of the frame of the translate by class representatives `h_c⁻¹ γ h_c'`, in the
coordinates of the lattice of the class `c`: the part in `X₀` is carried over by `S.classCoordX₀ c`,
and the part along `z` stays. -/
lemma movedFrameMiddleCoords_translateByClassReps (c c' : S.Classes) (γ : S.G E) :
    movedFrameMiddleCoords (S.translateByClassReps c c' γ).val.val =
      (S.classCoordX₀ c).fromCols (fromRows 0 (1 : Matrix Unit Unit (𝔸f E))) *
        finAdeleMatrix (movedFrameMiddleCoords γ.val.val) := by
  refine Matrix.ext fun i b ↦ ?_
  simp [movedFrameMiddleCoords, frameImage_translateByClassReps, classCoord_eq_fromBlocks, mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- The `movedFrameMiddleCoords` of the translate gives the coordinates in `X₀ ⊕ Ez` of the image of the frame
under `γ`, in the basis of the lattice `h_c Λ₀` of `c`. Take the products of these vectors with the
columns of `S.classCoordX₀ c`, using the Gram matrix `S.latticeMiddle (𝔸f E)` of `X₀ ⊕ Ez` in the
lattice basis. They equal the conjugate transpose of `framePartX₀ γ`, the coordinates in `X₀` of
that image, embedded in the finite adeles. -/
lemma movedFrameMiddleCoords_translateByClassReps_mul_classCoordX₀ (c c' : S.Classes) (γ : S.G E) :
    (movedFrameMiddleCoords (S.translateByClassReps c c' γ).val.val)ᴴ * S.latticeMiddle (𝔸f E) *
        S.classCoordX₀ c =
      (finAdeleMatrix (framePartX₀ γ))ᴴ := by
  -- The basis of `X₀` is orthonormal and orthogonal to `z`.
  have h_gram : ((S.classCoordX₀ c).fromCols (fromRows 0 (1 : Matrix Unit Unit (𝔸f E))))ᴴ *
      S.latticeMiddle (𝔸f E) * S.classCoordX₀ c = (S.ratMiddle (𝔸f E)).toCols₁ := by
    refine Matrix.ext fun i k ↦ ?_
    have h_entry : ((S.classCoord c)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * S.classCoord c)
        (.inr (.inl i)) (𝔰.indexX₀ k) =
          (S.ratMiddle (𝔸f E)).splitGram (.inr (.inl i)) (𝔰.indexX₀ k) :=
      congrFun₂ (classCoord_conj_splitGram c) _ _
    simpa [classCoord_eq_fromBlocks, splitGram, fromBlocks_conjTranspose, fromBlocks_multiply] using
      h_entry
  rw [movedFrameMiddleCoords_translateByClassReps, conjTranspose_mul,
    Matrix.mul_assoc _ _ (S.latticeMiddle (𝔸f E)),
    Matrix.mul_assoc, h_gram]
  refine Matrix.ext fun b k ↦ ?_
  simp [framePartX₀, middleGram, mul_apply, Matrix.one_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Let `Λ` be the lattice of the class `c`. The parts in `X₀` of two frames of terms over `c` with
the same matrix of products differ by vectors of `Λ ∩ X₀`. -/
lemma col_framePartX₀_sub_mem {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s' c'')
    (hZ : S.frameProducts γ' = S.frameProducts γ) (i : Fin (𝔰.ϱ + 1)) :
    ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ S.classLatticeX₀ c := by
  -- Both frames lie in `Λ`, and they have the same part along `z`.
  have hz_eq : γ'.val.val 𝔰.z (𝔰.besselFrame i) = γ.val.val 𝔰.z (𝔰.besselFrame i) := by
    simpa [frameProducts_top_apply, S.N_prime.ne_zero] using congrFun₂ hZ 𝔰.top i
  intro k
  have h_entry : (S.classCoordX₀ c *ᵥ ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) k =
      movedFrameMiddleCoords (S.translateByClassReps c c'' γ').val.val k i -
        movedFrameMiddleCoords (S.translateByClassReps c c' γ).val.val k i := by
    rw [movedFrameMiddleCoords_translateByClassReps, movedFrameMiddleCoords_translateByClassReps]
    simp [framePartX₀, hz_eq, mul_apply, mulVec, dotProduct, mul_sub]
  change (S.classCoordX₀ c *ᵥ ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) k ∈ Ô E
  rw [h_entry]
  exact sub_mem (termsOver.isIntMatrix_translateByClassReps h_over' _ _)
    (termsOver.isIntMatrix_translateByClassReps h_over _ _)

end PoincareMap.BesselSeriesData
