module

public import KeyTheorems.PoincareMap.RemainingTerms.TermLattices.Discriminants
public import KeyTheorems.PoincareMap.RemainingTerms.Links.OrthogonalLifts
public import KeyTheorems.PoincareMap.Abstract.AdelicLatticeIndices
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Gram matrices on the quotient by the common isotropic space

The first columns of an orthogonal lift span the common isotropic space
of two frames. Extend them to a basis of its orthogonal complement and
compute the Gram matrix on the quotient.

## Relation to the literature

Source: new. Part of the gain for pairs of terms in the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : BesselSeriesData E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

/-! ### The discriminant of `L¹` -/

/-- The column basis of the common Hermitian orthogonal space of `x` and `eStarCols E j`.
The name `orthogonalBasisRemainder` referred to the columns beyond the fixed part of the basis. -/
noncomputable def commonOrthogonalColumnBasis (x : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j) E) :
    Matrix 𝔰.BesselIndex
      (Fin (Module.finrank E ↥((xᴴ * S.ratGram).mulVecLin.ker ⊓
        ((eStarCols E j)ᴴ * S.ratGram).mulVecLin.ker))) E :=
  kernelExtensionColumns ((eStarCols E j)ᴴ * S.ratGram) (xᴴ * S.ratGram).mulVecLin.ker

lemma IsOrthogonalLift.commonOrthogonalColumnBasis_spec {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u) :
    let y := commonOrthogonalColumnBasis (S := S) u.toCols₁
    let r := Module.finrank E ↥(((u.toCols₁ᴴ * S.ratGram).mulVecLin.ker) ⊓
      ((eStarCols E j)ᴴ * S.ratGram).mulVecLin.ker)
    HasLeftInv (fromCols u.toCols₁ y) ∧
      u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
      card 𝔰.BesselIndex = card (IsotropicIndexAtOrAbove j ⊕ Fin r) + card (IsotropicIndexAtOrAbove j) := by
  -- The pairing with `u₁` is onto, as the vectors `e*_b`, `b ≥ j`, are dual to `u₁`, so its kernel
  -- `I^⊥` has the codimension `card (IsotropicIndexAtOrAbove j)`. It contains the columns of `u₁`.
  let φ : (𝔰.BesselIndex → E) →ₗ[E] IsotropicIndexAtOrAbove j → E :=
    (u.toCols₁ᴴ * S.ratGram).mulVecLin
  have h_dual : (eStarCols E j)ᴴ * S.ratGram * u.toCols₁ = 1 := congrArg toCols₁ hu.dual
  have h_self : u.toCols₁ᴴ * S.ratGram * u.toCols₁ = 0 := congrArg toCols₁ hu.toCols₁_mul_self
  have h_le : colSpan u.toCols₁ ≤ φ.ker := by
    rintro _ ⟨x, rfl⟩
    simp [φ, mulVec_mulVec, ← Matrix.mul_assoc, h_self]
  have h_det : ((eStarCols E j)ᴴ * S.ratGram * u.toCols₁).det ≠ 0 := by simp [h_dual]
  let y := commonOrthogonalColumnBasis (S := S) u.toCols₁
  let r := Module.finrank E ↥(φ.ker ⊓ ((eStarCols E j)ᴴ * S.ratGram).mulVecLin.ker)
  have h : IsBasisExtensionByKernelColumns ((eStarCols E j)ᴴ * S.ratGram) u.toCols₁ φ.ker y :=
    kernelExtensionColumns_spec h_det h_le
  change HasLeftInv (fromCols u.toCols₁ y) ∧
    u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
    card 𝔰.BesselIndex = card (IsotropicIndexAtOrAbove j ⊕ Fin r) + card (IsotropicIndexAtOrAbove j)
  refine ⟨h.hasLeftInv, mul_eq_zero_of_colSpan_le_ker h.colSpan_fromCols.le, ?_⟩
  have h_right : u.toCols₁ᴴ * S.ratGram * eStarCols E j = 1 := by
    simpa [Matrix.mul_assoc, Floors.IsHermitianUnit.conjTranspose_eq] using congrArg conjTranspose
      h_dual
  have h_range : φ.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun x ↦ ⟨eStarCols E j *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, h_right, one_mulVec]
  have h_ker : Module.finrank E φ.ker = card (IsotropicIndexAtOrAbove j ⊕ Fin r) := by
    rw [card_eq_finrank_colSpan h.hasLeftInv, h.colSpan_fromCols]
  calc
    card 𝔰.BesselIndex = Module.finrank E (𝔰.BesselIndex → E) :=
      (Module.finrank_fintype_fun_eq_card E).symm
    _ = Module.finrank E φ.range + Module.finrank E φ.ker :=
      φ.finrank_range_add_finrank_ker.symm
    _ = card (IsotropicIndexAtOrAbove j ⊕ Fin r) + card (IsotropicIndexAtOrAbove j) := by
      rw [h_range, finrank_top, h_ker, Module.finrank_fintype_fun_eq_card, add_comm]

/-- The first columns of an orthogonal lift, a basis of `I = A ∩ γ A`, extend to a basis of `I^⊥`
over `E` for the form `S.ratGram`: for some `y` the columns of `(u₁ | y)`, with `u₁` these first
columns, have a left inverse, are orthogonal to `I`, and are as many as the dimension of `I^⊥`. -/
lemma IsOrthogonalLift.exists_basis_orthogonal {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u) :
    ∃ (r : ℕ) (y : Matrix 𝔰.BesselIndex (Fin r) E), HasLeftInv (fromCols u.toCols₁ y) ∧
      u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
      card 𝔰.BesselIndex = card (IsotropicIndexAtOrAbove j ⊕ Fin r) + card (IsotropicIndexAtOrAbove j) := by
  exact ⟨_, commonOrthogonalColumnBasis (S := S) u.toCols₁, hu.commonOrthogonalColumnBasis_spec⟩

section Classes

variable {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j ⊕ τ) E} {μ : Type} [Fintype μ] [DecidableEq μ]
  {a : GL (IsotropicIndexAtOrAbove j) (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)} {ρ ρ' : Type}
  {t : Matrix 𝔰.BesselIndex ρ E} {t' : Matrix 𝔰.BesselIndex ρ' E}

variable (c q) in
/-- The coordinates of the classes modulo `I` of the rational vectors `t`, where `q` reads the
coordinates in `(Λ ∩ I^⊥)/(Λ ∩ I)` for the lattice `Λ` of the class `c`. -/
noncomputable abbrev classOf (t : Matrix 𝔰.BesselIndex ρ E) : Matrix μ ρ (𝔸f E) :=
  q * (S.classCoord c * finAdeleMatrix t)

/-- Let the first columns `u₁` of `u` span `I`. If the rational vectors `t` are orthogonal to `I`,
then in the lattice coordinates `S.classCoord c` of the class `c` they are orthogonal to every
adelic basis `u₁ a` of `I`. -/
lemma classCoord_orthogonal (ht : u.toCols₁ᴴ * S.ratGram * t = 0)
    (a : GL (IsotropicIndexAtOrAbove j) (𝔸f E)) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
      (S.classCoord c * finAdeleMatrix t) = 0 := by
  classical
  rw [conjTranspose_mul, Matrix.mul_assoc a.valᴴ, Matrix.mul_assoc a.valᴴ, classCoord_gram, ht]
  simp

/-- Let `c` be a class in `S.Classes`, `Λ` its lattice, and `I` the span of the first columns
`u.toCols₁` of the rational matrix `u`. In `S.classCoord c`-coordinates, the invertible `a` turns
`u.toCols₁` into a basis of `Λ ∩ I`. Let `B` be a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)` with coordinates `q`.
Take rational `t`, `t'` orthogonal to `I` for `S.ratGram`. Then their classes `classOf c q t`,
`classOf c q t'` have products for `Bᴴ * splitGram * B` equal to `tᴴ * S.ratGram * t'`, embedded in
the finite adeles by `finAdeleMatrix`. -/
lemma gram_classOf
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (ht : u.toCols₁ᴴ * S.ratGram * t = 0) (ht' : u.toCols₁ᴴ * S.ratGram * t' = 0) :
    (classOf c q t)ᴴ * (Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B) * classOf c q t' =
      finAdeleMatrix (tᴴ * S.ratGram * t') := by
  classical
  have h_herm : (S.latticeMiddle (𝔸f E)).splitGramᴴ = (S.latticeMiddle (𝔸f E)).splitGram :=
    (S.isUnimodular_latticeMiddle.splitGram (R := Ô E)).1
  rw [hq.gram_coord h_herm (classCoord_orthogonal ht a) (classCoord_orthogonal ht' a),
    classCoord_gram]

/-- If `u` is an orthogonal lift (`PoincareMap.BesselSeriesData.IsOrthogonalLift`), its first columns, a basis of
`I = A ∩ γ A`, are orthogonal to the others for the form `S.ratGram`. -/
lemma IsOrthogonalLift.toCols₁_mul_toCols₂ (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 :=
  congrArg toCols₂ hu.toCols₁_mul_self

/-- The first columns of an orthogonal lift are orthogonal to the `e_a` and the `γ e_a`. -/
lemma IsOrthogonalLift.toCols₁_mul_isotropicFramePair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * isotropicFramePair γ = 0 :=
  -- These are columns of the frame pair of `γ`.
  Matrix.ext fun x _ ↦ congrFun₂ hu.toCols₁_mul_framePair x _

/-- The first columns of an orthogonal lift are orthogonal to `z` and `γ z`, for `z` the last
vector of the frame. -/
lemma IsOrthogonalLift.toCols₁_mul_lastPair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * lastPair γ = 0 :=
  -- These are columns of the frame pair of `γ`.
  Matrix.ext fun x _ ↦ congrFun₂ hu.toCols₁_mul_framePair x _

/-- In the lattice coordinates of the class `c`, the vectors `e_a`, `γ e_a`, `a < j`, are the
vectors `e_a`, `k e_a` for `k = S.translateByClassReps c c' γ`. -/
lemma classCoord_mul_listPair :
    S.classCoord c * finAdeleMatrix (listPair j γ) = listPair j (S.translateByClassReps c c' γ) :=
  Matrix.ext fun x _ ↦ congrFun₂ classCoord_mul_isotropicFramePair x _

/-- Correct the lifted columns by the component along the isotropic subspace. -/
noncomputable def orthogonalLiftCorrection [DecidableEq τ]
    (a : GL (IsotropicIndexAtOrAbove j) (𝔸f E)) (l : Matrix (IsotropicIndexAtOrAbove j) 𝔰.BesselIndex (𝔸f E))
    (t : Matrix 𝔰.BesselIndex τ (𝔸f E)) : Matrix (IsotropicIndexAtOrAbove j ⊕ τ) τ (𝔸f E) :=
  fromRows (-(a.val * (l * t))) 1

private lemma fromCols_mul_orthogonalLiftCorrection {ι : Type*} [Fintype τ] [DecidableEq τ]
    (a : GL (IsotropicIndexAtOrAbove j) (𝔸f E))
    (l : Matrix (IsotropicIndexAtOrAbove j) 𝔰.BesselIndex (𝔸f E))
    (t : Matrix 𝔰.BesselIndex τ (𝔸f E))
    (p₁ : Matrix ι (IsotropicIndexAtOrAbove j) (𝔸f E)) (p₂ : Matrix ι τ (𝔸f E)) :
    fromCols p₁ p₂ * orthogonalLiftCorrection a l t = -(p₁ * a.val * (l * t)) + p₂ := by
  rw [orthogonalLiftCorrection, fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_one,
    ← Matrix.mul_assoc _ a.val]

omit [DecidableEq μ] in
lemma IsOrthogonalLift.orthogonalLiftCorrection_spec [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u)
    (l : Matrix (IsotropicIndexAtOrAbove j) 𝔰.BesselIndex (𝔸f E))
    (hl : let t := S.classCoord c * finAdeleMatrix u.toCols₂
      t = S.classCoord c * finAdeleMatrix u.toCols₁ * a.val * (l * t) + B * (q * t)) :
    let w := orthogonalLiftCorrection a l (S.classCoord c * finAdeleMatrix u.toCols₂)
    B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w ∧
      finAdeleMatrix (linkMatrix γ * u) * w = finAdeleMatrix v := by
  set t : Matrix 𝔰.BesselIndex τ (𝔸f E) := S.classCoord c * finAdeleMatrix u.toCols₂
  have h_split : S.classCoord c * finAdeleMatrix u =
      fromCols (S.classCoord c * finAdeleMatrix u.toCols₁) t :=
    (fromCols_toCols _).symm
  have h_class : t = S.classCoord c * finAdeleMatrix u.toCols₁ * a.val * (l * t) + B * (q * t) := hl
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [h_split, fromCols_mul_orthogonalLiftCorrection]
    exact eq_neg_add_of_add_eq h_class.symm
  · rw [hu.linkMatrix_mul, finAdeleMatrix, fromCols_map, fromCols_mul_orthogonalLiftCorrection]
    simp

/-- Let `u` be an orthogonal lift of `v`, and let `B` be a basis with coordinates `q` of the
quotient `(Λ ∩ I^⊥)/(Λ ∩ I)` of the lattice `Λ` of the class `c`. The representatives `B q t` of the
classes of the lifts `t = u.toCols₂` of `v` are adelic combinations `u w` of the columns of `u`, and
`linkMatrix γ` again sends them to the columns of `v`. -/
lemma IsOrthogonalLift.exists_mul_classOf_eq_and_linkMatrix_mul_eq [Fintype τ]
    (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q) :
    ∃ w : Matrix (IsotropicIndexAtOrAbove j ⊕ τ) τ (𝔸f E),
      B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w ∧
      finAdeleMatrix (linkMatrix γ * u) * w = finAdeleMatrix v := by
  classical
  -- A vector `x` orthogonal to `I` is `ι (l x) + B (q x)`, for the basis `ι` of `I`.
  obtain ⟨l, -, hl⟩ := hq.exists_eq_add
  let t := S.classCoord c * finAdeleMatrix u.toCols₂
  exact ⟨orthogonalLiftCorrection a l t,
    hu.orthogonalLiftCorrection_spec l (hl (classCoord_orthogonal hu.toCols₁_mul_toCols₂ a))⟩

/-- Let `u` be an orthogonal lift of `v` at `j`. Its first columns `u₁ = u.toCols₁`, one for each
`b ≥ j`, then lie in `A`. Let `a` be an invertible matrix over the finite adeles `𝔸f E`. Write the
columns of `u₁ a` in the basis of the lattice of `c`, by `S.classCoord c`, and suppose that their
entries lie in the ring `Ô E` of integral finite adeles. Then for every `k` in the finite-adelic
unitary group, each of these columns lies in the `Ô E`-span `colLattice` of the columns
`e₁, …, e_ϱ, k e₁, …, k e_ϱ` of `isotropicFramePair k`. -/
lemma IsOrthogonalLift.col_mem_colLattice_isotropicFramePair {τ : Type} {S : BesselSeriesData E 𝔰}
    {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j ⊕ τ) E} {a : GL (IsotropicIndexAtOrAbove j) (𝔸f E)}
    (hu : IsOrthogonalLift j γ v u)
    (h_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)) (k : S.GFin)
    (x : IsotropicIndexAtOrAbove j) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val).col x ∈
      colLattice (Ô E) (isotropicFramePair k) := by
  -- The column lies in `A`, so it is the combination of the `e_b` with its own integral entries.
  set ι : Matrix 𝔰.BesselIndex (IsotropicIndexAtOrAbove j) (𝔸f E) :=
    S.classCoord c * finAdeleMatrix u.toCols₁ * a.val with hι
  have h_rows (b : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : ι (inr b) x = 0 := by
    rw [hι, hu.toCols₁_eq_fromRows, classCoord_eq_fromBlocks]
    simp [Matrix.mul_apply]
  let y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E := Sum.elim (fun b ↦ ι (inl b) x) 0
  have hy_int : y ∈ intVectors (Ô E) (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) := by
    rintro (b | b)
    · exact h_int (inl b) x
    · exact zero_mem (Ô E)
  have hy_eq : isotropicFramePair k *ᵥ y = ι.col x := by
    ext (b | b)
    · simp [y, mulVec, dotProduct, Matrix.one_apply]
    · simp [y, mulVec, dotProduct, h_rows]
  exact ⟨y, hy_int, hy_eq⟩

/-- Let `u` be an orthogonal lift of `v`, and let `B` be a basis with coordinates `q` of the
quotient `(Λ ∩ I^⊥)/(Λ ∩ I)`, with Gram matrix `J₀`. Let `p` be the classes of `z` and `γ z`, for
`z` the last vector of the frame, of norm `-N`. When `J₀` is bordered to `J₀ + N⁻¹ J₀ p p* J₀`, the
classes of the lifts `u.toCols₂` have the Gram matrix of `v` for `S.positivePairGram`, the form on pairs
of middle coordinates that is half the sum of the two middle forms plus `N⁻¹` times the norms of the
products with `z`. -/
lemma IsOrthogonalLift.gram_classOf_add_border (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hN : (S.N : E) ≠ 0) :
    let J₀ : Matrix μ μ (𝔸f E) := Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B
    let p : Matrix μ (Unit ⊕ Unit) (𝔸f E) := classOf c q (lastPair γ)
    (classOf c q u.toCols₂)ᴴ * (J₀ + (principalIdele (.mk0 (S.N : E) hN))⁻¹ •
        (J₀ * p * pᴴ * J₀)) * classOf c q u.toCols₂ =
      finAdeleMatrix (vᴴ * S.positivePairGram * v) := by
  intro J₀ p
  have h_lifts : u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 := hu.toCols₁_mul_toCols₂
  have h_last : u.toCols₁ᴴ * S.ratGram * lastPair γ = 0 := hu.toCols₁_mul_lastPair
  have h_border : (classOf c q u.toCols₂)ᴴ * (J₀ * p * pᴴ * J₀) * classOf c q u.toCols₂ =
      (classOf c q u.toCols₂)ᴴ * J₀ * p * (pᴴ * J₀ * classOf c q u.toCols₂) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h_border,
    gram_classOf hq h_lifts h_lifts, gram_classOf hq h_lifts h_last,
    gram_classOf hq h_last h_lifts, ← hu.gram_add_border]
  simp [Matrix.map_add, Units.smul_def, Matrix.mul_assoc, finAdeleMatrix_conjTranspose,
    Floors.IsHermitianUnit.conjTranspose_eq]

/-- **Jacobi's identity in the quotient.** Let the columns of `v` have the orthogonal lifts `u`, let
`k = S.translateByClassReps c c' γ` be the finite-adelic form of `γ`, and let `B` be a basis with
coordinates `q` of `(Λ ∩ I^⊥)/(Λ ∩ I)`. Suppose that `γ` has cell rank `j`, that the frame pair of
`k` is integral, that the rank of the quotient is twice the number of indices `i < j` plus the
number of columns of `v`, and that the classes of the lifts of `v e` form a primitive matrix. Let
`F` be the classes of the `e_i` and `k e_i` with `i < j`, and `latticeIndex` the index of their
lattice in the integral vectors of their span. Then the squared discriminant `S.linkDiscSq v e` of
the lattice with basis `v e` times `latticeIndex ^ 2` is the square of `S.normalizedLeadingMinorNorm j γ`, the
normalized norm of the leading minor of order `j` of the frame products of `γ`, and `F` spans the
classes of all `e_i` and `k e_i`. -/
lemma IsOrthogonalLift.linkDiscSq_mul_sq_eq [HasPrimitiveRoot5040 E] [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u) (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hj : S.HasCellRank j γ) (hk : IsIntMatrix (Ô E) (framePair (S.translateByClassReps c c' γ)))
    (h_rank : card μ = card (IsotropicIndexBelow j ⊕ IsotropicIndexBelow j) + card τ) {e : GL τ (𝔸f E)}
    (h_prim : IsPrimitiveMatrix (Ô E) (classOf c q u.toCols₂ * e.val)) :
    let F : Matrix μ (IsotropicIndexBelow j ⊕ IsotropicIndexBelow j) (𝔸f E) :=
      q * listPair j (S.translateByClassReps c c' γ)
    let latticeIndex : ℕ := submoduleIndex (intVectors (Ô E) (IsotropicIndexBelow j ⊕ IsotropicIndexBelow j))
      (preimageLattice (Ô E) F)
    S.linkDiscSq v e * latticeIndex ^ 2 = S.normalizedLeadingMinorNorm j γ ^ 2 ∧
      ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
        (q * isotropicFramePair (S.translateByClassReps c c' γ)).col x ∈ colSpan F := by
  -- In the quotient adjoin `z'`, `z''` of norm `N`. Jacobi's identity compares the Gram matrix `G`
  -- of the isotropic lists `(e_a, z + z')`, `(γ e_a, γ z + z'')`, `a < j`, with that of the lifts
  -- of `v e`, which are orthogonal to these lists.
  intro F latticeIndex
  set J₀ : Matrix μ μ (𝔸f E) := Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B
  have h_isotropic : u.toCols₁ᴴ * S.ratGram * isotropicFramePair γ = 0 :=
    hu.toCols₁_mul_isotropicFramePair
  -- The two lists consist of columns of the isotropic pair.
  have h_list : u.toCols₁ᴴ * S.ratGram * listPair j γ = 0 :=
    Matrix.ext fun x b ↦ congrFun₂ h_isotropic x _
  have h_both : u.toCols₁ᴴ * S.ratGram * fromCols (listPair j γ) (lastPair γ) = 0 := by
    rw [mul_fromCols, h_list, hu.toCols₁_mul_lastPair, fromCols_zero]
  have h_lifts : u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 := hu.toCols₁_mul_toCols₂
  have h_perp : (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    congrArg toCols₂ hu.orthogonal
  have h_perp_list : (listPair j γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    Matrix.ext fun b x ↦ congrFun₂ h_perp _ x
  have hF : F = classOf c q (listPair j γ) := by rw [classOf, classCoord_mul_listPair]
  have hN : (S.N : E) ≠ 0 := by simp [Nat.Prime.ne_zero]
  let N : (𝔸f E)ˣ := principalIdele (.mk0 S.N hN)
  let G : Matrix ((IsotropicIndexBelow j ⊕ IsotropicIndexBelow j) ⊕ Unit ⊕ Unit)
      ((IsotropicIndexBelow j ⊕ IsotropicIndexBelow j) ⊕ Unit ⊕ Unit) E :=
    (fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
      fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)
  have hG : genIndex (finAdeleMatrix G).det =
      (S.N ^ (2 * numInfPlaces E) * S.normalizedLeadingMinorNorm j γ) ^ 2 := by
    rw [← hj.abs_norm_leadingAndLastMinor, ← abs_norm_det_gram_eq_abs_norm_leadingAndLastMinor_sq,
      ← genIndex_algebraMap, RingHom.map_det]
    rfl
  have hG_gram : finAdeleMatrix G = (fromCols F (classOf c q (lastPair γ)))ᴴ * J₀ *
      fromCols F (classOf c q (lastPair γ)) + fromBlocks 0 0 0 (N • 1) := by
    rw [hF, ← mul_fromCols, ← mul_fromCols, ← fromCols_map, gram_classOf hq h_both h_both]
    simp [G, N, Matrix.map_add, fromBlocks_map, Units.smul_def]
  have h_orth : Fᴴ * J₀ * (classOf c q u.toCols₂ * e.val) = 0 := by
    rw [hF, ← Matrix.mul_assoc, gram_classOf hq h_list h_lifts, h_perp_list]
    simp
  have hG_ne : genIndex (finAdeleMatrix G).det ≠ 0 := by
    simp [hG, hj.normalizedLeadingMinorNorm_pos.ne', Nat.Prime.ne_zero]
  have hJ₀ : IsUnimodular (Ô E) J₀ := hq.isUnimodular S.isUnimodular_latticeMiddle.splitGram
  have hF_int : IsIntMatrix (Ô E) F := hq.isIntMatrix_coord.mul fun x y ↦ hk x _
  let n : Matrix μ τ (𝔸f E) := classOf c q u.toCols₂ * e.val
  let p : Matrix μ (Unit ⊕ Unit) (𝔸f E) := classOf c q (lastPair γ)
  obtain ⟨h_span, h_jacobi⟩ :
      (∀ x : μ → 𝔸f E, nᴴ *ᵥ J₀ *ᵥ x = 0 → x ∈ colSpan F) ∧
        genIndex (nᴴ * (J₀ + N⁻¹ • (J₀ * p * pᴴ * J₀)) * n).det *
          latticeIndex ^ 2 *
          genIndex N.val ^ card (Unit ⊕ Unit) = genIndex (finAdeleMatrix G).det :=
    jacobi_perp_discriminant hJ₀ hF_int h_prim h_orth h_rank p N hG_gram (.inr hG_ne)
      (some (ValuationPairOps.finAdele (E := E)))
  constructor
  · -- The map to the complement of the two lists is an isometry for `S.positivePairGram`.
    have h_det : (finAdeleMatrix (vᴴ * S.positivePairGram * v)).det =
        algebraMap E (𝔸f E) (vᴴ * S.positivePairGram * v).det := (RingHom.map_det _ _).symm
    rw [hG, gram_mul, genIndex_det_conj, hu.gram_classOf_add_border hq hN, h_det,
      genIndex_algebraMap] at h_jacobi
    have h_index : genIndex N.val = (S.N : ℝ) ^ (2 * numInfPlaces E) := by
      simp [N, genIndex_natCast, ← pow_mul, mul_comm 2]
    rw [h_index, card_sum, Fintype.card_unit] at h_jacobi
    refine mul_left_cancel₀ (a := ((S.N : ℝ) ^ (2 * numInfPlaces E)) ^ 2)
      (by simp [Nat.Prime.ne_zero]) ?_
    rw [← mul_pow, ← h_jacobi, linkDiscSq]
    ring
  · have h_zero : (classOf c q u.toCols₂ * e.val)ᴴ * J₀ *
        (q * isotropicFramePair (S.translateByClassReps c c' γ)) = 0 := by
      rw [← classCoord_mul_isotropicFramePair, conjTranspose_mul, Matrix.mul_assoc e.valᴴ,
        Matrix.mul_assoc e.valᴴ, gram_classOf hq h_lifts h_isotropic,
        orthogonal_symm Floors.IsHermitianUnit.conjTranspose_eq h_perp]
      simp
    intro x
    refine h_span _ ?_
    rw [mulVec_mulVec]
    exact funext fun b ↦ congrFun₂ h_zero b x

end Classes

end PoincareMap.BesselSeriesData
