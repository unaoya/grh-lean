module

public import KeyTheorems.PoincareMap.Series.FittingSpaceGroups
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

/-!
# Bessel coordinates of source forms

The group identifications preserve the embedding of the unitary group of
the definite block. At the chosen level, source forms are described by values on
the class representatives and by Bessel coordinates.

## Main definitions and results

* `sourceFormCoords` identifies the level space with its Bessel coordinates.
* `sourceDim_eq_card_mul_finrank` counts the source dimension.

## Relation to the literature

Source: new. Bessel coordinates of the source forms of the Poincaré map, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

/-!
## Groups of a graded fitting space and source forms in Bessel coordinates

* `PoincareMap.BesselSeriesData.MatchesGradedSpace.adelicToFin_adelicEquiv_inclX`, `PoincareMap.BesselSeriesData.MatchesGradedSpace.finiteEquiv_inclX`,
  `PoincareMap.BesselSeriesData.MatchesGradedSpace.adelicToInf_inclX`: the embeddings of U(X₀) agree.
-/

open Matrix in
/-- In the labelling `𝔰.besselIndexEquiv`, the matrix acting by m on κ and trivially on the string
of length 2ϱ + 1 is the block matrix with m in the κ-block and the identity elsewhere. -/
lemma MatrixAlgebra.Shape.submatrix_fromBlocks_besselIndexEquiv (𝔰 : Shape) {R : Type*} [Zero R] [One R]
    (m : Matrix 𝔰.κ 𝔰.κ R) :
    (fromBlocks m 0 0 1).submatrix 𝔰.besselIndexEquiv.symm 𝔰.besselIndexEquiv.symm =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks m 0 0 1) 0 0 1) := by
  -- Compare entries block by block; what is left is arithmetic of the string indices.
  ext (i | (i | i) | i) (j | (j | j) | j) <;>
    simp [besselIndexEquiv, one_apply, Fin.ext_iff] <;> lia

open Matrix in
/-- A Kronecker product acts on a product vector factor by factor. -/
lemma PoincareMap.kroneckerPi_mulVec_prod {T : Type} [Fintype T] [DecidableEq T] {I : T → Type}
    [∀ v : T, Fintype (I v)] (M : ∀ v : T, Matrix (I v) (I v) ℂ) (z : ∀ v : T, I v → ℂ)
    (i : ∀ v : T, I v) :
    (kroneckerPi M *ᵥ fun j : ∀ v : T, I v ↦ ∏ v : T, z v (j v)) i =
      ∏ v : T, (M v *ᵥ z v) (i v) := by
  simp [kroneckerPi, mulVec, dotProduct, Finset.prod_univ_sum, Finset.prod_mul_distrib]

namespace PoincareMap
namespace BesselSeriesData
namespace MatchesGradedSpace

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Matrix Equiv Grading

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : BesselSeriesData E 𝔰}
variable {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ}
variable {V : Space E 𝔰.BesselIndex ε} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- The grade of an index in the grading Y is twice the difference of ϱ and its level. -/
lemma gradeOf_eq_two_mul_sub_level
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (i : 𝔰.BesselIndex) :
    Y.gradeOf i = 2 * (𝔰.ϱ - BesselIndex.level i) := by
  rcases i with i | (i | i) | i <;>
    simp [X.index_eq, gradeOf, BesselIndex.level, Shape.besselIndexEquiv] <;> lia

/-- Under `X.adelicEquiv`, the unipotent group of the grading Y corresponds to the Bessel unipotent
group `besselU` of the adelic group of S. -/
lemma mem_unipotent_iff_mem_besselU
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) {g : UnitaryGroups.G E ε} :
    g ∈ Y.unipotent ↔ X.adelicEquiv g ∈ besselU := by
  -- Both groups prescribe some entries `(i, j)` of the same matrix to be those of the identity,
  -- and the prescribed entries are the same.
  have h_entry (i j : 𝔰.BesselIndex) :
      -Y.gradeOf j ≤ -Y.gradeOf i ↔ BesselIndex.level j ≤ BesselIndex.level i := by
    simp only [X.gradeOf_eq_two_mul_sub_level]
    lia
  exact forall₂_congr fun i j ↦ imp_congr_left (h_entry i j)

/-- Under `X.adelicEquiv`, the Bessel group of the grading Y corresponds to the Bessel group
`besselS` of the adelic group of S. -/
lemma mem_besselGroup_iff_mem_besselS
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) {g : UnitaryGroups.G E ε} :
    g ∈ Y.besselGroup ↔ X.adelicEquiv g ∈ besselS := by
  -- Both groups prescribe entries `(i, j)` of the same matrix, in the columns `j` of the string
  -- vectors of grade `≥ 0`, to be those of the identity; check each block of columns.
  have h_entry (i j : 𝔰.BesselIndex) :
      (Y.indexEquiv.symm j).isRight ∧ 0 ≤ Y.gradeOf j ∧ Y.gradeOf i ≤ Y.gradeOf j ↔
        BesselIndex.level j ≤ BesselIndex.level i ∧
          (Floors.FloorGroups.floorOf j < 𝔰.n ∧ BesselIndex.level j < 𝔰.n ∨ 𝔰.n < 𝔰.n) := by
    simp only [X.gradeOf_eq_two_mul_sub_level]
    rcases j with j | (j | j) | j <;>
      simp [X.index_eq, BesselIndex.level, Shape.besselIndexEquiv] <;> grind
  rw [Y.mem_besselGroup]
  refine forall₂_congr fun i j ↦ ?_
  constructor
  · intro h hj
    obtain ⟨h_string, h_nonneg, h_grade⟩ := (h_entry i j).mpr hj
    exact h h_string h_nonneg h_grade
  · intro h h_string h_nonneg h_grade
    exact h ((h_entry i j).mp ⟨h_string, h_nonneg, h_grade⟩)

/-- The adelic isomorphism for a matched graded space carries its Bessel subgroup to the
Bessel subgroup in split coordinates. -/
theorem map_besselGroup_eq_besselS
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    Y.besselGroup.map X.adelicEquiv.toMonoidHom = Shape.Form.besselS := by
  ext g
  rw [Subgroup.mem_map_equiv]
  simpa only [MulEquiv.apply_symm_apply] using
    (X.mem_besselGroup_iff_mem_besselS (g := X.adelicEquiv.symm g))

/-- The adelic isomorphism for a matched graded space carries its unipotent subgroup to the
Bessel unipotent subgroup in split coordinates. -/
theorem map_unipotent_eq_besselU
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    Y.unipotent.map X.adelicEquiv.toMonoidHom = Shape.Form.besselU := by
  ext g
  rw [Subgroup.mem_map_equiv]
  simpa only [MulEquiv.apply_symm_apply] using
    (X.mem_unipotent_iff_mem_besselU (g := X.adelicEquiv.symm g))

/-- The image of `Y.inclX a` under `X.adelicEquiv` is, as a matrix over the adeles, the block matrix
that acts by `G.toUnitary a` on the κ block and fixes all other basis vectors. -/
lemma coe_adelicEquiv_inclX
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : UnitaryGroups.G E (1 : 𝔰.κ → ℤˣ)) :
    ((X.adelicEquiv (Y.inclX a)).val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸 E)) =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks (G.toUnitary a).val 0 0 1) 0 0 1) := by
  rw [← Shape.submatrix_fromBlocks_besselIndexEquiv, ← X.index_eq]
  simp [adelicEquiv, inclX, U.reindex, U.sum]

/-- For `a` in the adelic unitary group of U(X₀) on κ: map `Y.inclX a` by `X.adelicEquiv`, then take
the finite part in the lattice basis (`S.adelicToFin`). The result is `S.inclHFin a.2`. -/
lemma adelicToFin_adelicEquiv_inclX
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : UnitaryGroups.G E (1 : 𝔰.κ → ℤˣ)) :
    S.adelicToFin (X.adelicEquiv (Y.inclX a)) = S.inclHFin a.2 := by
  have h_snd : ((G.toUnitary a).val : Matrix 𝔰.κ 𝔰.κ (𝔸 E)).map Prod.snd = a.2.val := rfl
  simp [adelicToFin, U.map, inclHFin, toBesselH, Units.ext_iff, coe_adelicEquiv_inclX,
    fromBlocks_map, h_snd]

/-- The isomorphism `X.finiteEquiv` takes the finite part of `Y.inclX a` to `S.inclHFin a.2`. -/
lemma finiteEquiv_inclX
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : UnitaryGroups.G E (1 : 𝔰.κ → ℤˣ)) :
    X.finiteEquiv (Y.inclX a).2 = S.inclHFin a.2 := by
  -- `X.finiteEquiv` is `S.adelicToFin ∘ X.adelicEquiv` conjugated by `S.inclHFin η`, which commutes
  -- with `S.inclHFin a.2` because η is central in `Gf E 𝔰.κ`.
  rw [finiteEquiv_eq_conj_adelicToFin, adelicToFin_adelicEquiv_inclX,
    ((X.central _).map _).inv_mul_cancel]

/-- The isomorphism `X.finiteEquiv` takes the embedding `Y.inclXFin` of the finite adelic points of
U(X₀) to `S.inclHFin`. -/
lemma finiteEquiv_inclXFin (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : Gf E 𝔰.κ) :
    X.finiteEquiv (Y.inclXFin a) = S.inclHFin a :=
  -- `Y.inclXFin a` is by definition the finite component of `Y.inclX (1, a)`.
  X.finiteEquiv_inclX (1, a)

/-- At each infinite place v, the embedding `Y.inclX` of the adelic unitary group U(X₀) on κ,
rescaled into `𝔰.G₁`, is the embedding `toBesselH` applied to the component at v. -/
lemma adelicToInf_inclX
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : UnitaryGroups.G E (1 : 𝔰.κ → ℤˣ)) :
    S.adelicToInf (X.adelicEquiv (Y.inclX a)) =
      fun v : NumberField.InfinitePlace E ↦ toBesselH 𝔰 1
        ⟨a.1 v, signMatrix_one (n := 𝔰.κ) ▸ (a.1 v).property⟩ := by
  -- The diagonal rescaling `basisScale` is 1 on κ, so conjugating by it fixes this block matrix.
  have h_fst (v : NumberField.InfinitePlace E) (i j : 𝔰.κ) :
      ((G.toUnitary a).val i j).1 v = (a.1 v).val i j := rfl
  ext v (i | (i | i) | i) (j | (j | j) | j) <;>
    simp +contextual [adelicToInf_apply, coe_adelicEquiv_inclX, basisScale, toBesselH, h_fst,
      Matrix.one_apply, Nat.Prime.ne_zero, apply_ite Prod.fst, ite_apply]

/-- A Weyl index as the tuple of its indices at the infinite places. -/
def weylIndexEquivPi (weight : NumberField.InfinitePlace E → ℕ → ℕ) :
    WeylIndex 𝔰.κ weight ≃ ∀ v, WeylIndex 𝔰.κ (fun _ : Unit ↦ weight v) :=
  (funUnique Unit (WeylIndex 𝔰.κ weight)).symm.trans (piComm _)

/-- The tensor product of the local coordinate matrices, with rows indexed by global Weyl indices. -/
def weylBesselMatrix
    (A : (v : NumberField.InfinitePlace E) →
      Matrix (WeylIndex 𝔰.κ (fun _ : Unit ↦ kw v)) (S.besselSystem v).Index ℂ) :
    Matrix (WeylIndex 𝔰.κ kw) S.BesselCoord ℂ :=
  (kroneckerPi A).submatrix (weylIndexEquivPi kw) id

/-- The tensor product of the local changes of coordinates on the values of the Bessel functions. -/
noncomputable def weylBesselEquivOfLocalMatrices
    (A : (v : NumberField.InfinitePlace E) →
      Matrix (WeylIndex 𝔰.κ fun _ : Unit ↦ kw v) (S.besselSystem v).Index ℂ)
    (A' : (v : NumberField.InfinitePlace E) →
      Matrix (S.besselSystem v).Index (WeylIndex 𝔰.κ fun _ : Unit ↦ kw v) ℂ)
    (hAA' : ∀ v, A v * A' v = 1) (hA'A : ∀ v, A' v * A v = 1) :
    (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ) :=
  toLinearEquivRight'OfInv
    (M := (kroneckerPi A').submatrix id (weylIndexEquivPi kw)) (M' := weylBesselMatrix A)
    (by simp [weylBesselMatrix, ← coe_refl, ← kroneckerPi_mul, hA'A])
    (by simp [weylBesselMatrix, ← coe_refl, ← kroneckerPi_mul, hAA'])

/-- Equivariance of the tensor product under the local unitary actions. -/
lemma weylBesselEquivOfLocalMatrices_spec
    (A : (v : NumberField.InfinitePlace E) →
      Matrix (WeylIndex 𝔰.κ fun _ : Unit ↦ kw v) (S.besselSystem v).Index ℂ)
    (A' : (v : NumberField.InfinitePlace E) →
      Matrix (S.besselSystem v).Index (WeylIndex 𝔰.κ fun _ : Unit ↦ kw v) ℂ)
    (hAA' : ∀ v, A v * A' v = 1) (hA'A : ∀ v, A' v * A v = 1)
    (hA : ∀ (v : NumberField.InfinitePlace E) (g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)),
      A v * ((S.besselSystem v).rep g).val =
        (schur (fun _ ↦ kw v) fun _ : Unit ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * A v)
    (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ) :
    weylBesselEquivOfLocalMatrices A A' hAA' hA'A x ᵥ*
        kroneckerPi (fun v ↦ ((S.besselSystem v).rep (g v)).val) =
      weylBesselEquivOfLocalMatrices A A' hAA' hA'A
        (schur kw (fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) := by
  let e := weylIndexEquivPi (𝔰 := 𝔰) kw
  let M := weylBesselMatrix A
  have h_schur (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      (schur kw fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ =
        (kroneckerPi fun v ↦
          (schur (fun _ ↦ kw v) fun _ : Unit ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ).submatrix e e := by
    ext i j
    rw [transpose_apply, schur_apply_eq_prod .refl]
    rfl
  have h_law :
      M * kroneckerPi (fun v ↦ ((S.besselSystem v).rep (g v)).val) =
        (schur kw fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * M := by
    dsimp only [M, weylBesselMatrix]
    rw [h_schur, submatrix_mul_equiv, ← kroneckerPi_mul]
    simp only [← hA, kroneckerPi_mul]
    rfl
  change x ᵥ* M ᵥ* kroneckerPi (fun v ↦ ((S.besselSystem v).rep (g v)).val) =
    (schur kw (fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) ᵥ* M
  rw [vecMul_vecMul, h_law, ← vecMul_vecMul, vecMul_transpose]

/-- If the graded hermitian space V fits the filling data S, there is a linear isomorphism A from
functions on `WeylIndex 𝔰.κ kw` to functions on `S.BesselCoord` with this property. For every family
g of unitary κ×κ matrices g v, one per infinite place v, and every x, the vector A x times
`kroneckerPi` of the matrices `(S.besselSystem v).rep (g v)` equals A applied to `schur kw` of the
transposes (g v)ᵀ times x. -/
lemma exists_weylBesselEquiv (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    ∃ A : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ),
      ∀ (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ),
        A x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
            ((S.besselSystem v).rep (g v) :
              Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ)) =
          A (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) := by
  -- Multiply on the right by the Kronecker product `M` over the infinite places of the local
  -- matrices `A v`, with inverses `A' v`, that `IsDiscreteSeriesBessel.exists_conj_rep_eq_schur`
  -- gives.
  let I (v : NumberField.InfinitePlace E) : Type := WeylIndex 𝔰.κ fun _ : Unit ↦ kw v
  have h_local (v : NumberField.InfinitePlace E) :
      ∃ (A : Matrix (I v) (S.besselSystem v).Index ℂ)
        (A' : Matrix (S.besselSystem v).Index (I v) ℂ),
        A * A' = 1 ∧ A' * A = 1 ∧ ∀ g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          A * ((S.besselSystem v).rep g).val =
            (schur (fun _ ↦ kw v) fun _ : Unit ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * A :=
    (X.isDiscreteSeriesBessel v).exists_conj_rep_eq_schur
  choose A A' hAA' hA'A hA using h_local
  exact ⟨weylBesselEquivOfLocalMatrices A A' hAA' hA'A,
    weylBesselEquivOfLocalMatrices_spec A A' hAA' hA'A hA⟩

/-- A fixed change of coordinates as in `exists_weylBesselEquiv`, from the values of forms to the
dual of the values of the Bessel function. -/
def weylBesselEquiv
    (h : S.MatchesGradedSpace V l kw Y η fitScale fitChange)
    : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ) :=
  h.exists_weylBesselEquiv.choose

/-- The change of coordinates `X.weylBesselEquiv` turns the Schur matrix of the transposes of the
g v into right multiplication by the Kronecker product of the local representations. -/
lemma weylBesselEquiv_vecMul (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange)
    (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ) :
    X.weylBesselEquiv x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
        ((S.besselSystem v).rep (g v) : Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ))
          =
      X.weylBesselEquiv
        (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) :=
  X.exists_weylBesselEquiv.choose_spec g x

/-- The linear isomorphism that sends an algebraic form of weight kw and level `S.sourceLevel` to
its values at the class representatives, in the coordinates `weylBesselEquiv`. -/
def sourceFormCoords (h : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    levelSpace (algFormRep kw 0) S.sourceLevel ≃ₗ[ℂ] EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  -- Evaluate at the class representatives, change coordinates in each class, then uncurry.
  freeLevelEquiv (stdSpace E 𝔰.κ).embFin (Space.weightRep kw 0 (stdSpace E 𝔰.κ)) 1
    S.classAut_eq_bot Quot.out_eq ≪≫ₗ LinearEquiv.piCongrRight
    (fun _ ↦ h.weylBesselEquiv) ≪≫ₗ LinearEquiv.symm
      (WithLp.linearEquiv .. ≪≫ₗ LinearEquiv.curry ..)

/-- Translate a source form by the scalar `z`, then take its Bessel coordinates in the
fitting graded space. -/
def translatedSourceFormCoords (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange)
    (z : unitary (𝔸f E)) :
    levelSpace (algFormRep kw 0) S.sourceLevel ≃ₗ[ℂ] EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  LinearMap.GeneralLinearGroup.toLinearEquiv
    ((algFormCentralRep (κ := kw) (e := 0) (J := S.sourceLevel) (χ := 1)).asGroupHom z) ≪≫ₗ
      X.sourceFormCoords

/-- If V fits the filling data S with weight kw, then `S.sourceDim` is the number of classes times
the dimension of the representation of weight kw. -/
lemma sourceDim_eq_card_mul_finrank (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    S.sourceDim = Fintype.card S.Classes * Module.finrank ℂ (WeylIndex 𝔰.κ kw → ℂ) := by
  rw [X.weylBesselEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, sourceDim]

/-- Let E be a CM field, and let V, with grading Y, fit the filling data S: among other conditions,
the Bessel system of S at each infinite place v has type (l v, kw v), and η is central. Let X₀ be
the hermitian space on `𝔰.κ` with the standard definite form. The space of algebraic forms on U(X₀)
of weight (kw, 0) and level `S.sourceLevel` has dimension `S.sourceDim`. This equals the number of
double cosets `S.Classes` of U(X₀) at that level times the dimension of `WeylIndex 𝔰.κ kw → ℂ`, the
representation of weight kw, and it is positive. -/
theorem finrank_levelSpace_eq_sourceDim {ε : 𝔰.BesselIndex → ℤˣ}
    {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
    {V : Space E 𝔰.BesselIndex ε} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}
    [DiscreteSeries.UnitarySignFrame 𝔰 ε] (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    Module.finrank ℂ (levelSpace (algFormRep kw 0) S.sourceLevel) = S.sourceDim ∧
    S.sourceDim = Fintype.card S.Classes * Module.finrank ℂ (WeylIndex 𝔰.κ kw → ℂ) ∧
    0 < S.sourceDim := by
  refine ⟨?_, X.sourceDim_eq_card_mul_finrank, Nat.mul_pos Fintype.card_pos Fintype.card_pos⟩
  -- The level is free, so a form has one arbitrary value at each class.
  rw [X.sourceDim_eq_card_mul_finrank, Fintype.card_eq_nat_card]
  exact finrank_levelSpace_smoothFormRep S.classAut_eq_bot

end MatchesGradedSpace
end BesselSeriesData
end PoincareMap

end
