module

public import New.PoincareMap.RemainingTerms.Data.ColumnLatticeBases
public import New.PoincareMap.RemainingTerms.Data.SiegelLemma

/-!
# Discriminants of lattices and sums over sublattices

Lattices of rational subspaces of a space with the standard hermitian form, written over `Ô`;
their discriminants; and a bound for the sum of a negative power of the index over all sublattices
of finite index.

The bound for the sum over sublattices is a consequence of Hey's formula for the zeta function of a
lattice. Here it is proved directly, by induction on the rank, over any
commutative ring whose ideals of finite index are principal.

The formula that compares the discriminant of `L ∩ W` with that of the dual lattice in `W^⊥` is
`New.Filling.jacobi_perp_discriminant`, stated for Gram determinants.
-/

@[expose] public section

noncomputable section

namespace New.Filling

open NumberField Matrix Module ENNReal

variable {E κ P : Type} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] [Fintype κ]
  [Fintype P] {r : ℕ}

/-- Let `𝔸f E` be the finite adeles of the number field `E` and `Ô E` the integral ones. An
`Ô E`-submodule `L` of `(𝔸f E) ^ κ` is a lattice of rank `r` if it is spanned over `Ô E` by the
columns of `x a`, where the `r` columns of `x` are independent vectors in `E ^ κ` and `a` is an
invertible `r × r` matrix over `𝔸f E`. -/
def IsLatticeOfRank (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : Prop :=
  ∃ (x : Matrix κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
    HasLeftInv x ∧ colLattice (Ô E) (finAdeleMatrix x * a.1) = L

/-- The discriminant is the infimum of the presentation values `√(genIndex (Bᴴ * B).det)` for
rank-`r` presentations `B` of the lattice. The set of values is a singleton for a rank-`r` lattice
by invariance under integral change of basis, and the infimum of the empty set is zero. -/
def discriminant (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : ℝ :=
  sInf {d | ∃ (x : Matrix κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
    HasLeftInv x ∧ colLattice (Ô E) (finAdeleMatrix x * a.1) = L ∧
      √(genIndex ((finAdeleMatrix x * a.1)ᴴ * (finAdeleMatrix x * a.1)).det) = d}

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- If `x` has a left inverse over `E` and `a` is an invertible matrix over the finite adeles
`𝔸f E`, then `finAdeleMatrix x * a` (with `x` read over `𝔸f E`) has a left inverse over `𝔸f E`. -/
lemma hasLeftInv_finAdeleMatrix_mul {x : Matrix κ (Fin r) E} (hx : HasLeftInv x)
    (a : GL (Fin r) (𝔸f E)) : HasLeftInv (finAdeleMatrix x * a.1) := by
  obtain ⟨l, hl⟩ := hx
  have h_map : finAdeleMatrix l * finAdeleMatrix x = 1 := by
    rw [← Matrix.map_mul (f := algebraMap E (𝔸f E)), hl, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨a⁻¹.1 * finAdeleMatrix l, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (finAdeleMatrix l), h_map, Matrix.one_mul, a.inv_mul]

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `B`, `C` be matrices over `𝔸f E` whose columns have the same `Ô E`-span, and
let `B` have a left inverse. Then the Gram determinants `det (Bᴴ * B)` and `det (Cᴴ * C)`, with `ᴴ`
the conjugate transpose, have the same generalised index: `genIndex a` is the inverse of the factor
by which a unit `a` scales Haar measure, and `0` for a non-unit. -/
lemma genIndex_det_gram_eq_of_colLattice_eq {B C : Matrix κ (Fin r) (𝔸f E)} (hB : HasLeftInv B)
    (h_eq : colLattice (Ô E) B = colLattice (Ô E) C) :
    genIndex (Bᴴ * B).det = genIndex (Cᴴ * C).det := by
  -- The bases differ by an integral matrix with integral inverse.
  obtain ⟨l, hl⟩ : ∃ l : Matrix (Fin r) κ (𝔸f E), l * B = 1 := hB
  let U := columnCoordinates l C
  obtain ⟨hU_int, hU⟩ := columnCoordinates_spec hl h_eq.ge
  have h_range := range_mulVecLin_le_of_colLattice_le h_eq.le
  have hU_unit : IsUnit U := Matrix.mulVec_surjective_iff_isUnit.1 fun w ↦ by
    obtain ⟨v, hv⟩ : B *ᵥ w ∈ LinearMap.range C.mulVecLin := h_range ⟨w, rfl⟩
    change C *ᵥ v = B *ᵥ w at hv
    rw [← hU, ← mulVec_mulVec] at hv
    refine ⟨v, ?_⟩
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hl, Matrix.one_mul, one_mulVec]
      using congrArg l.mulVec hv
  have h_det := (Matrix.isUnit_iff_isUnit_det U).1 hU_unit
  have hCU : (U⁻¹ * l) * C = 1 := by
    rw [← hU, Matrix.mul_assoc, ← Matrix.mul_assoc l, hl, Matrix.one_mul,
      Matrix.nonsing_inv_mul U h_det]
  have hV_int : IsIntMatrix (Ô E) U⁻¹ := by
    have h_coords := (columnCoordinates_spec hCU h_eq.le).1
    simpa only [columnCoordinates, Matrix.mul_assoc, hl, Matrix.mul_one] using h_coords
  rw [← hU]
  have h_gram : (B * U)ᴴ * (B * U) = Uᴴ * (Bᴴ * B) * U := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h_gram]
  exact genIndex_det_conj_of_isIntMatrix hU_int hV_int
    (Matrix.nonsing_inv_mul U h_det) (Matrix.mul_nonsing_inv U h_det)

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `x` be a matrix over `E` with a left inverse, `a` an invertible matrix over
`𝔸f E`, and `B = finAdeleMatrix x * a`, with `x` read over `𝔸f E`. The discriminant of the
`Ô E`-span of the columns of `B`, is `√(genIndex (Bᴴ * B).det)`. -/
lemma discriminant_colLattice {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) (a : GL (Fin r) (𝔸f E)) :
    discriminant r (colLattice (Ô E) (finAdeleMatrix x * a.1)) =
      √(genIndex ((finAdeleMatrix x * a.1)ᴴ * (finAdeleMatrix x * a.1)).det) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨x, a, hx, rfl, rfl⟩, ?_⟩
  rintro d ⟨y, b, _, h_eq, rfl⟩
  exact (congrArg Real.sqrt
    (genIndex_det_gram_eq_of_colLattice_eq (hasLeftInv_finAdeleMatrix_mul hx a) h_eq.symm)).le

open ComplexOrder in
omit [HasPrimitiveRoot5040 E] in
/-- Let `E` be a CM field, with `ᴴ` the conjugate transpose for its complex conjugation. If the
columns of `x` are independent over `E` (`x` has a left inverse), then their Gram determinant
`det (xᴴ * x)` for the standard hermitian form is not zero. -/
lemma det_gram_ne_zero {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) : (xᴴ * x).det ≠ 0 := by
  -- At a complex embedding the Gram matrix of independent vectors is positive definite.
  obtain ⟨l, hl⟩ := hx
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h_inj : (x.map φ).mulVec.Injective := HasLeftInv.injective_mulVec
    ⟨l.map φ, by rw [← Matrix.map_mul, hl, Matrix.map_one _ φ.map_zero φ.map_one]⟩
  have h_det : φ (xᴴ * x).det = ((x.map φ)ᴴ * x.map φ).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose]
  intro h_zero
  rw [h_zero, map_zero] at h_det
  exact (PosDef.conjTranspose_mul_self _ h_inj).det_pos.ne h_det

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `L` be a lattice of rank `r` in `(𝔸f E) ^ κ`: the `Ô E`-span of the columns
of `x a`, where `x` has `r` independent columns over `E` and `a` is invertible over `𝔸f E`. Then
the discriminant of `L`, the square root of the generalised index `genIndex` of the Gram
determinant of such a basis, is positive. -/
lemma IsLatticeOfRank.discriminant_pos {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) : 0 < discriminant r L := by
  obtain ⟨x, a, hx, rfl⟩ := hL
  have h_gram : (finAdeleMatrix x * a.1)ᴴ * (finAdeleMatrix x * a.1) =
      a.1ᴴ * finAdeleMatrix (xᴴ * x) * a.1 := by
    simp [finAdeleMatrix_conjTranspose, Matrix.mul_assoc]
  have h_unit : IsUnit (finAdeleMatrix (xᴴ * x)).det := by
    simpa only [RingHom.map_det, RingHom.mapMatrix_apply] using
      (det_gram_ne_zero hx).isUnit.map (algebraMap E (𝔸f E))
  rw [discriminant_colLattice hx, h_gram, genIndex_det_conj]
  exact Real.sqrt_pos.2 (mul_pos (genIndex_pos h_unit.unit) (pow_pos (genIndex_pos a.det) 2))

/-- For an adelic matrix `B` and an invertible adelic matrix `A`, passing from `B` to `B * A`
multiplies the square root of the generalised index `genIndex` of the Gram determinant by the
generalised index of `det A`. -/
lemma sqrt_genIndex_det_gram_mul (B : Matrix κ (Fin r) (𝔸f E)) (A : GL (Fin r) (𝔸f E)) :
    √(genIndex ((B * A.val)ᴴ * (B * A.val)).det) =
      √(genIndex (Bᴴ * B).det) * genIndex A.val.det := by
  have h_gram : (B * A.val)ᴴ * (B * A.val) = A.valᴴ * (Bᴴ * B) * A.val := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h_gram, genIndex_det_conj, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq]
  exact (genIndex_pos A.det).le

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `B` be a matrix over `𝔸f E` with a left inverse, and `M` a submodule of
finite index in the `Ô E`-span `colLattice` of the columns of `B`. Then `M` is spanned by the
columns of `B * A` for some `A` invertible over `𝔸f E`, and the index of `M` is `genIndex (det A)`,
the inverse of the factor by which `det A` scales Haar measure. -/
lemma exists_colLattice_mul_eq_of_le {B : Matrix κ (Fin r) (𝔸f E)} (hB : HasLeftInv B)
    {M : Submodule (Ô E) (κ → 𝔸f E)} (h_le : M ≤ colLattice (Ô E) B)
    (h_index : submoduleIndex M (colLattice (Ô E) B) ≠ 0) :
    ∃ A : GL (Fin r) (𝔸f E), colLattice (Ô E) (B * A.val) = M ∧
      (submoduleIndex M (colLattice (Ô E) B) : ℝ) = genIndex A.val.det := by
  -- In the coordinates of `B` the submodule `M` has finite index in `Ô ^ r`, so it has a basis `A`.
  let M₀ : Submodule (Ô E) (Fin r → 𝔸f E) := M.comap (B.mulVecLin.restrictScalars (Ô E))
  have h₀_le : M₀ ≤ intVectors (Ô E) (Fin r) := fun v hv ↦ by
    obtain ⟨w, hw, hwv⟩ : ∃ w ∈ intVectors (Ô E) (Fin r), B *ᵥ w = B *ᵥ v := h_le hv
    obtain ⟨l, hl⟩ := hB
    have h_cancel (y : Fin r → 𝔸f E) : l *ᵥ B *ᵥ y = y := by rw [mulVec_mulVec, hl, one_mulVec]
    rwa [← h_cancel v, ← hwv, h_cancel]
  have h₀_index : submoduleIndex M₀ (intVectors (Ô E) (Fin r)) =
      submoduleIndex M (colLattice (Ô E) B) :=
    M.toAddSubgroup.relIndex_comap B.mulVecLin.toAddMonoidHom _
  let A := finiteIndexBasis h₀_le (h₀_index.trans_ne h_index)
  have hA : colLattice (Ô E) A.val = M₀ := colLattice_finiteIndexBasis h₀_le (h₀_index.trans_ne h_index)
  have hA_int : IsIntMatrix (Ô E) A.val := fun i j ↦ h₀_le (hA.le (col_mem_colLattice j)) i
  refine ⟨A, ?_, ?_⟩
  · rw [colLattice_mul, hA, Submodule.map_comap_eq_self (h_le.trans LinearMap.map_le_range)]
  · rw [← h₀_index, ← hA, submoduleIndex_colLattice_intVectors hA_int]

/-- An `Ô E`-submodule `M` of finite index in a lattice `L` of rank `r` is a lattice of the same
rank, and its discriminant is the discriminant of `L` times the index `submoduleIndex M L` of `M` in
`L`. -/
lemma IsLatticeOfRank.of_le_and_discriminant_eq_mul_index {L M : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (h_le : M ≤ L) (h_index : submoduleIndex M L ≠ 0) :
    IsLatticeOfRank r M ∧ discriminant r M = discriminant r L * submoduleIndex M L := by
  obtain ⟨x, a, hx, rfl⟩ := hL
  obtain ⟨A, hM, h_det⟩ :=
    exists_colLattice_mul_eq_of_le (hasLeftInv_finAdeleMatrix_mul hx a) h_le h_index
  have h_basis : finAdeleMatrix x * (a * A).val = finAdeleMatrix x * a.val * A.val :=
    (Matrix.mul_assoc ..).symm
  refine ⟨⟨x, a * A, hx, by rw [Units.val_mul, ← Matrix.mul_assoc, hM]⟩, ?_⟩
  rw [h_det, ← hM, ← h_basis, discriminant_colLattice hx, discriminant_colLattice hx, h_basis,
    sqrt_genIndex_det_gram_mul]

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. A lattice of rank `r` is the `Ô E`-span in `(𝔸f E) ^ κ` of the columns of `x a`,
with `r` independent columns of `x` over `E` and `a` invertible over `𝔸f E`. An `Ô E`-submodule `M`
of finite index (`submoduleIndex M L` is not `0`) in such a lattice `L` is again one. -/
lemma IsLatticeOfRank.of_submoduleIndex_ne_zero {L M : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (h_le : M ≤ L) (h_index : submoduleIndex M L ≠ 0) :
    IsLatticeOfRank r M :=
  (hL.of_le_and_discriminant_eq_mul_index h_le h_index).1

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `L` be a lattice of rank `r` in `(𝔸f E) ^ κ`: the `Ô E`-span of the columns
of `B = x a`, with `r` independent columns of `x` over `E` and `a` invertible over `𝔸f E`. If `M` is
an `Ô E`-submodule of `L` of finite non-zero index `submoduleIndex M L`, then its discriminant is
that of `L` times this index. -/
lemma IsLatticeOfRank.discriminant_eq_mul_submoduleIndex {L M : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (h_le : M ≤ L) (h_index : submoduleIndex M L ≠ 0) :
    discriminant r M = discriminant r L * submoduleIndex M L :=
  (hL.of_le_and_discriminant_eq_mul_index h_le h_index).2

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- The `Ô`-span `colLattice` of the columns of `B` lies in `preimageLattice (Ô E) H`, the vectors
that `H` maps to integral ones, if and only if `H * B` has all entries in `Ô`. -/
lemma colLattice_le_preimageLattice_iff {σ τ : Type} [Fintype τ] {H : Matrix σ κ (𝔸f E)}
    {B : Matrix κ τ (𝔸f E)} :
    colLattice (Ô E) B ≤ preimageLattice (Ô E) H ↔ IsIntMatrix (Ô E) (H * B) := by
  classical
  exact ⟨fun h_le i j ↦ h_le (col_mem_colLattice j) i,
    fun h_int ↦ colLattice_le fun j i ↦ h_int i j⟩

variable [DecidableEq κ]

omit [IsCMField E] [HasPrimitiveRoot5040 E] [DecidableEq κ] in
/-- The image under a rational matrix `η` of the lattice spanned by the columns of `x a` is the
lattice spanned by the columns of `(η x) a`. -/
lemma map_colLattice_finAdeleMatrix_mul (η : Matrix κ κ E) (x : Matrix κ (Fin r) E)
    (a : Matrix (Fin r) (Fin r) (𝔸f E)) :
    (colLattice (Ô E) (finAdeleMatrix x * a)).map
        ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E)) =
      colLattice (Ô E) (finAdeleMatrix (η * x) * a) := by
  have h_map : finAdeleMatrix (η * x) = finAdeleMatrix η * finAdeleMatrix x := Matrix.map_mul
  rw [h_map, Matrix.mul_assoc, colLattice_mul (finAdeleMatrix η)]

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- A matrix `η` over `E` with a left inverse maps a lattice of rank `r` in `(𝔸f E) ^ κ` (the
`Ô E`-span of the adelic basis `x a` of an `r`-dimensional subspace of `E ^ κ`) to a lattice of
rank `r`. -/
lemma IsLatticeOfRank.map_of_hasLeftInv {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : HasLeftInv η) :
    IsLatticeOfRank r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) := by
  obtain ⟨x, a, ⟨xInv, hxInv⟩, rfl⟩ := hL
  obtain ⟨ηInv, hηInv⟩ := hη
  refine ⟨η * x, a, ⟨xInv * ηInv, ?_⟩, (map_colLattice_finAdeleMatrix_mul η x a.val).symm⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ηInv, hηInv, Matrix.one_mul, hxInv]

/-- An isometry `η` of the standard hermitian form over `E` (`ηᴴ * η = 1`) keeps the discriminant
of a lattice of rank `r`, that is, the square root of the generalised index of the Gram determinant
of a basis of the lattice. -/
lemma IsLatticeOfRank.discriminant_map_of_unitary {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : ηᴴ * η = 1) :
    discriminant r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) =
      discriminant r L := by
  -- The basis `x a` is moved to `(η x) a`, which has the same Gram matrix.
  obtain ⟨x, a, ⟨xInv, hxInv⟩, rfl⟩ := hL
  have h_inv : xInv * ηᴴ * (η * x) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ηᴴ, hη, Matrix.one_mul, hxInv]
  have hη_adelic : (finAdeleMatrix η)ᴴ * finAdeleMatrix η = 1 := by
    simp [← finAdeleMatrix_conjTranspose, ← Matrix.map_mul, hη]
  have h_gram : (finAdeleMatrix (η * x) * a.val)ᴴ * (finAdeleMatrix (η * x) * a.val) =
      (finAdeleMatrix x * a.val)ᴴ * (finAdeleMatrix x * a.val) := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc (finAdeleMatrix η)ᴴ, hη_adelic]
  rw [map_colLattice_finAdeleMatrix_mul, discriminant_colLattice ⟨xInv * ηᴴ, h_inv⟩,
    discriminant_colLattice ⟨xInv, hxInv⟩, h_gram]

/-- An isometry `η` of the standard hermitian form over `E` (`ηᴴ * η = 1`) maps a lattice of rank
`r` to a lattice of rank `r` with the same discriminant. -/
lemma IsLatticeOfRank.map_of_unitary {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : ηᴴ * η = 1) :
    IsLatticeOfRank r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) ∧
    discriminant r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) =
      discriminant r L :=
  ⟨hL.map_of_hasLeftInv ⟨ηᴴ, hη⟩, hL.discriminant_map_of_unitary hη⟩

section Saturated

variable {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)}

/-- The rational vectors in the finite adelic linear span of a lattice. -/
def rationalSpan (L : Submodule (Ô E) (κ → 𝔸f E)) : Submodule E (κ → E) :=
  let emb : (κ → E) →ₗ[E] κ → 𝔸f E :=
    LinearMap.pi fun i ↦ (Algebra.linearMap E (𝔸f E)).comp (LinearMap.proj i)
  ((Submodule.span (𝔸f E) (L : Set (κ → 𝔸f E))).restrictScalars E).comap emb

omit [IsCMField E] [HasPrimitiveRoot5040 E] [DecidableEq κ] in
lemma rationalSpan_colLattice {x : Matrix κ (Fin r) E} (hx : HasLeftInv x)
    (a : GL (Fin r) (𝔸f E)) :
    rationalSpan (colLattice (Ô E) (finAdeleMatrix x * a.val)) = colSpan x := by
  let B := finAdeleMatrix x * a.val
  have h_span : Submodule.span (𝔸f E) (colLattice (Ô E) B : Set (κ → 𝔸f E)) = colSpan B := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨v, -, rfl⟩
      exact ⟨v, rfl⟩
    · rw [colSpan, Matrix.range_mulVecLin]
      exact Submodule.span_le.2 fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span (col_mem_colLattice i)
  have h_comp : colSpan B = colSpan (finAdeleMatrix x) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨a.val *ᵥ v, by
        change finAdeleMatrix x *ᵥ (a.val *ᵥ v) = (finAdeleMatrix x * a.val) *ᵥ v
        rw [mulVec_mulVec]⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨a⁻¹.val *ᵥ v, ?_⟩
      change (finAdeleMatrix x * a.val) *ᵥ (a⁻¹.val *ᵥ v) = finAdeleMatrix x *ᵥ v
      rw [mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  ext v
  change (algebraMap E (𝔸f E) ∘ v) ∈
      Submodule.span (𝔸f E) (colLattice (Ô E) B : Set (κ → 𝔸f E)) ↔ v ∈ colSpan x
  rw [h_span, h_comp]
  constructor
  · rintro ⟨w, hw : finAdeleMatrix x *ᵥ w = _⟩
    obtain ⟨l, hl⟩ := hx
    let z := l *ᵥ v
    have h_l : finAdeleMatrix l * finAdeleMatrix x = 1 := by
      rw [← Matrix.map_mul, hl]
      simp
    have hz : algebraMap E (𝔸f E) ∘ z = w := by
      change (algebraMap E (𝔸f E) ∘ (l *ᵥ v)) = w
      calc _ = finAdeleMatrix l *ᵥ (algebraMap E (𝔸f E) ∘ v) :=
             funext ((algebraMap E (𝔸f E)).map_mulVec l v)
        _ = w := by rw [← hw, mulVec_mulVec, h_l, one_mulVec]
    refine ⟨z, funext fun i ↦ (algebraMap E (𝔸f E)).injective ?_⟩
    have h_map : (algebraMap E (𝔸f E) ∘ (x *ᵥ z)) = algebraMap E (𝔸f E) ∘ v :=
      (funext ((algebraMap E (𝔸f E)).map_mulVec x z)).trans
        (show finAdeleMatrix x *ᵥ (algebraMap E (𝔸f E) ∘ z) = _ by rw [hz, hw])
    exact congrFun h_map i
  · rintro ⟨z, rfl⟩
    exact ⟨algebraMap E (𝔸f E) ∘ z, (funext ((algebraMap E (𝔸f E)).map_mulVec x z)).symm⟩

/-- The saturated lattice of a subspace `V` of `E ^ κ` for a matrix `H` with left inverse `H'`: the
`Ô`-span of the chosen basis `sublatticeBasis u V`, where `u` is the identity `H' * H = 1`. Its
columns are adelic points of `V`, and their image under `H` is a primitive integral matrix. -/
def saturatedLattice (u : H' * H = 1) (V : Submodule E (κ → E)) : Submodule (Ô E) (κ → 𝔸f E) :=
  colLattice (Ô E) (sublatticeBasis u V)

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- The matrix `H`, which has the left inverse `H'`, maps the saturated lattice of `V` to integral
vectors. -/
lemma saturatedLattice_le (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    saturatedLattice h_left_inv V ≤ preimageLattice (Ô E) H :=
  colLattice_le_preimageLattice_iff.2 (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv V).left

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- The saturated lattice of `V` is a lattice whose rank is the dimension of `V`. -/
lemma isLatticeOfRank_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    IsLatticeOfRank (finrank E V) (saturatedLattice h_left_inv V) := by
  let y := subspaceColumnBasis V
  let a := sublatticeMultiplier h_left_inv V
  have hy_inv : HasLeftInv y := ⟨_, (subspaceColumnBasis_spec V).1⟩
  have h_basis := sublatticeBasis_eq h_left_inv V
  exact ⟨y, a, hy_inv, by rw [saturatedLattice, h_basis]⟩

/-- The discriminant of the saturated lattice of `V` is `sublatticeDiscriminant h_left_inv V`, the
square root of the generalised index of the Gram determinant of its chosen basis. -/
lemma discriminant_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    discriminant (finrank E V) (saturatedLattice h_left_inv V) =
      sublatticeDiscriminant h_left_inv V := by
  let y := subspaceColumnBasis V
  let a := sublatticeMultiplier h_left_inv V
  have hy_inv : HasLeftInv y := ⟨_, (subspaceColumnBasis_spec V).1⟩
  have h_basis := sublatticeBasis_eq h_left_inv V
  rw [saturatedLattice, sublatticeDiscriminant, h_basis, discriminant_colLattice hy_inv]

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let the matrix `H` over `𝔸f E` have the left inverse `H'`, and let `V` be a
subspace of `E ^ κ`. Suppose that, for every adelic matrix `m` with `finrank E V` columns, the Gram
matrix `mᴴ * m` has entries in `Ô E` whenever `H * m` has. Then the discriminant
`sublatticeDiscriminant h_left_inv V` is at least `1`. -/
lemma one_le_sublatticeDiscriminant (h_left_inv : H' * H = 1) (V : Submodule E (κ → E))
    (h_int : ∀ m : Matrix κ (Fin (finrank E V)) (𝔸f E),
      IsIntMatrix (Ô E) (H * m) → IsIntMatrix (Ô E) (mᴴ * m)) :
    1 ≤ sublatticeDiscriminant h_left_inv V := by
  -- The Gram determinant is integral, and it is a unit because the discriminant is positive.
  have h_pos : 0 < sublatticeDiscriminant h_left_inv V := by
    simpa [discriminant_saturatedLattice] using
      (isLatticeOfRank_saturatedLattice h_left_inv V).discriminant_pos
  set m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_left_inv V) with hm
  rw [sublatticeDiscriminant, ← hm] at h_pos ⊢
  have h_unit : IsUnit (mᴴ * m).det := genIndex.apply_ne_zero_iff.1 (Real.sqrt_pos.1 h_pos).ne'
  have h_gram_int : IsIntMatrix (Ô E) (mᴴ * m) :=
    h_int m (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv V).left
  exact Real.one_le_sqrt.2 (one_le_genIndex h_gram_int.det_mem h_unit)

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones, and let the matrix `H` over `𝔸f E` have the left inverse `H'`. Let `L` be a
lattice of rank `r` that `H` maps to integral vectors: the `Ô E`-span in `(𝔸f E) ^ κ` of the columns
of `x a`, with `r` independent columns of `x` over `E` and `a` invertible over `𝔸f E`. Then `L` is
spanned by the columns of `S * A` for some subspace `W` of `E ^ κ` of dimension `r` and some
integral `A` invertible over `𝔸f E`. Here `S = sublatticeBasis h_left_inv W` is the chosen basis of
the saturated lattice of `W`. The discriminant of a lattice is the square root of `genIndex` of the
Gram determinant of a basis, with `genIndex u` the inverse of the factor by which a unit `u` scales
Haar measure; that of `L` is `sublatticeDiscriminant h_left_inv W`, the one of `S`, times
`genIndex (det A)`. -/
lemma IsLatticeOfRank.exists_eq_colLattice_sublatticeBasis_mul {L : Submodule (Ô E) (κ → 𝔸f E)}
    {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)} (h_left_inv : H' * H = 1)
    (hL : IsLatticeOfRank r L) (h_le : L ≤ preimageLattice (Ô E) H) :
    ∃ (W : Submodule E (κ → E)) (A : GL (Fin (finrank E W)) (𝔸f E)),
      finrank E W = r ∧
      IsIntMatrix (Ô E) A.val ∧
      colLattice (Ô E) ((sublatticeBasis h_left_inv W) * A.val) = L ∧
      discriminant r L = sublatticeDiscriminant h_left_inv W * genIndex A.val.det := by
  classical
  -- Let `x a` be a basis of `L`, and `S = y b` the basis of the saturated lattice of the span `W`
  -- of `x`. Then `x = y T` with `T` invertible, and `A = b⁻¹ T a`.
  obtain ⟨x, a, hx, rfl⟩ := hL
  obtain ⟨W, hW⟩ : ∃ W : Submodule E (κ → E), colSpan x = W := ⟨colSpan x, rfl⟩
  obtain rfl : finrank E W = r := by
    rw [← hW, LinearMap.finrank_range_of_inj hx.injective_mulVec, Module.finrank_fin_fun]
  set S : Matrix κ (Fin (finrank E W)) (𝔸f E) := sublatticeBasis h_left_inv W with hS
  let A := sublatticeCoordinateChange h_left_inv hW.le (det_gram_ne_zero hx) a
  have hA : S * A.val = finAdeleMatrix x * a.val :=
    (sublatticeCoordinateChange_spec h_left_inv hW.le (det_gram_ne_zero hx) a).symm
  -- `A` is integral: it is an integral left inverse of `H S` times the integral matrix `H (x a)`.
  have hA_int : IsIntMatrix (Ô E) A.val := by
    obtain ⟨p, hp_int, hp : p * (H * S) = 1⟩ :=
      (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv W).right
    have h_int : IsIntMatrix (Ô E) (p * (H * (finAdeleMatrix x * a.val))) :=
      hp_int.mul (colLattice_le_preimageLattice_iff.1 h_le)
    rwa [← hA, ← Matrix.mul_assoc H, ← Matrix.mul_assoc p, hp, Matrix.one_mul] at h_int
  refine ⟨W, A, rfl, hA_int, by rw [← hS, hA], ?_⟩
  rw [discriminant_colLattice hx, ← hA, sqrt_genIndex_det_gram_mul, sublatticeDiscriminant, ← hS]

/-- The saturation is taken in the rational span of the input lattice. -/
lemma IsLatticeOfRank.exists_sublatticeBasis_mul {L : Submodule (Ô E) (κ → 𝔸f E)}
    (h_left_inv : H' * H = 1) (hL : IsLatticeOfRank r L) (h_le : L ≤ preimageLattice (Ô E) H) :
    let V := rationalSpan L
    ∃ A : GL (Fin (finrank E V)) (𝔸f E),
      finrank E V = r ∧ IsIntMatrix (Ô E) A.val ∧ colLattice (Ô E) (sublatticeBasis h_left_inv V * A.val) = L ∧
        discriminant r L = sublatticeDiscriminant h_left_inv V * genIndex A.val.det := by
  obtain ⟨V, A, h_dim, hA, h_lattice, h_disc⟩ := hL.exists_eq_colLattice_sublatticeBasis_mul h_left_inv h_le
  have hV : rationalSpan L = V := by
    rw [← h_lattice, sublatticeBasis_eq, Matrix.mul_assoc, ← Units.val_mul,
      rationalSpan_colLattice ⟨_, (subspaceColumnBasis_spec V).1⟩, (subspaceColumnBasis_spec V).2]
  dsimp only
  rw [hV]
  exact ⟨A, h_dim, hA, h_lattice, h_disc⟩

end Saturated

/-- Let `E` be a CM field with a primitive 5040th root of unity. Every ideal of finite index in the
ring `Ô E` of integral finite adeles is principal. -/
lemma isPrincipal_of_cardQuot_ne_zero (I : Ideal (Ô E)) (hI : I.cardQuot ≠ 0) : I.IsPrincipal := by
  -- `I` contains its index, a non-zero integer, so it is generated by an ideal of `𝓞 E`.
  have h_mem : algebraMap (𝓞 E) (Ô E) I.cardQuot ∈ I := by
    simpa [Submodule.cardQuot] using AddSubgroup.nsmul_index_mem I.toAddSubgroup 1
  have h_fg : I.FG := by
    rw [← map_under_Ô (Nat.cast_ne_zero.2 hI) h_mem]
    exact Ideal.FG.map (IsNoetherian.noetherian _) _
  exact (IsAdelic.isValuationPair.isBezout (R := Ô E)).isPrincipal_of_FG I h_fg

omit [Fintype κ] [DecidableEq κ] in
/-- For an adelic matrix `B` with `r` columns, the sum of `[L : M] ^ (-(r + μ))` over the submodules
`M` of finite index in the span `L = colLattice (Ô E) B` of its columns is at most `ζ(μ) ^ r`, where
`ζ(μ) = idealZeta (Ô E) μ` is the sum of `[Ô : I] ^ (-μ)` over the ideals `I` of finite index. -/
lemma tsum_submoduleIndex_colLattice_inv_pow_le (B : Matrix κ (Fin r) (𝔸f E)) (μ : ℕ) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ colLattice (Ô E) B ∧
        submoduleIndex M (colLattice (Ô E) B) ≠ 0},
      (submoduleIndex M.1 (colLattice (Ô E) B) : ℝ≥0∞)⁻¹ ^ (r + μ) ≤ idealZeta (Ô E) μ ^ r := by
  let f := columnLatticeMap (R := Ô E) B
  have hf : LinearMap.range f = _ := columnLatticeMap_spec (R := Ô E) B
  rw [← hf, show idealZeta (Ô E) μ = submoduleZeta (Ô E) (Ô E) μ from rfl]
  exact (tsum_relIndex_range_le_submoduleZeta f (r + μ)).trans
    (submoduleZeta_pi_le isPrincipal_of_cardQuot_ne_zero r μ)

omit [DecidableEq κ] in
/-- For a lattice `L` of rank `r`, the sum of `[L : M] ^ (-(r + μ))` over the sublattices `M` of
finite index is at most `ζ(μ) ^ r`, where `ζ(μ) = idealZeta (Ô E) μ` is the sum of
`[Ô : I] ^ (-μ)` over the ideals `I` of finite index in `Ô`. (Hey's formula would give the sum
exactly, as a product of zeta values; only this bound is used, and it is proved without the
formula.) -/
theorem IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (μ : ℕ) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ L ∧ submoduleIndex M L ≠ 0},
      (submoduleIndex M.1 L : ℝ≥0∞)⁻¹ ^ (r + μ) ≤ idealZeta (Ô E) μ ^ r := by
  obtain ⟨x, a, -, rfl⟩ := hL
  exact tsum_submoduleIndex_colLattice_inv_pow_le _ μ

end New.Filling

end
