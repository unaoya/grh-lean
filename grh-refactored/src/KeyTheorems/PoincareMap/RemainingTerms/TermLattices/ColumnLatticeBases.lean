module

public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import KeyTheorems.PoincareMap.SiegelWeil.Mass

/-!
# Bases of column lattices

The columns of an integral Hermite matrix span the original column lattice.
For a finite-index lattice of integral adeles, apply this to the index
multiple of the coordinate basis and a representative from each coset.

## Relation to the literature

Source: undetermined. General facts on bases of column lattices of integral matrices over the finite
adeles; no reference is recorded here.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace MatrixAlgebra.IsValuationPair
end MatrixAlgebra.IsValuationPair
namespace PoincareMap.Filling
end PoincareMap.Filling

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap
namespace Filling
open MatrixAlgebra.Filling UnitaryGroups.Filling

open NumberField Matrix Module ENNReal

section Columns

variable {A l m n : Type} [CommRing A] {R : Subring A} [Fintype m] [Fintype n]

/-- The lattice of the columns of `B * C` is the image under `B` of that of the columns of `C`. -/
lemma colLattice_mul (B : Matrix l m A) (C : Matrix m n A) :
    colLattice R (B * C) = (colLattice R C).map (B.mulVecLin.restrictScalars R) := by
  rw [colLattice, colLattice, ← Submodule.map_comp, mulVecLin_mul, LinearMap.restrictScalars_comp]

/-- Coordinates in a column lattice whose generating matrix admits a left inverse. -/
def columnCoordinates [Fintype l] (L : Matrix m l A) (C : Matrix l n A) : Matrix m n A :=
  L * C

private lemma mem_colLattice_iff_mulVec {B : Matrix l m A} {y : l → A} :
    y ∈ colLattice R B ↔ ∃ v ∈ intVectors R m, B *ᵥ v = y := Iff.rfl

omit [Fintype m] [Fintype n] in
private lemma columnCoordinates_col [Fintype l] (L : Matrix m l A)
    (C : Matrix l n A) (j : n) :
    (columnCoordinates L C).col j = L *ᵥ C.col j := rfl

/-- The coordinates are integral when the target columns are in the generating column lattice. -/
lemma columnCoordinates_spec [Fintype l] {B : Matrix l m A} {C : Matrix l n A}
    {L : Matrix m l A} [DecidableEq m] (hL : L * B = 1)
    (h_le : colLattice R C ≤ colLattice R B) :
    IsIntMatrix R (columnCoordinates L C) ∧ B * columnCoordinates L C = C := by
  classical
  have h_coords (j : n) : (columnCoordinates L C).col j ∈ intVectors R m ∧
      B *ᵥ (columnCoordinates L C).col j = C.col j := by
    have h_col : C.col j ∈ colLattice R B := h_le (col_mem_colLattice j)
    obtain ⟨v, hv_int, hv⟩ := mem_colLattice_iff_mulVec.mp h_col
    have h_v : (columnCoordinates L C).col j = v := by
      rw [columnCoordinates_col, ← hv, mulVec_mulVec, hL, one_mulVec]
    rw [h_v]
    exact ⟨hv_int, hv⟩
  exact ⟨fun i j ↦ (h_coords j).1 i, ext_col fun j ↦ (h_coords j).2⟩

/-- Inclusion of integral column lattices implies inclusion of the corresponding linear ranges. -/
lemma range_mulVecLin_le_of_colLattice_le {B : Matrix l m A} {C : Matrix l n A}
    (h_le : colLattice R C ≤ colLattice R B) :
    LinearMap.range C.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  classical
  rw [Matrix.range_mulVecLin]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨v, -, hv⟩ := mem_colLattice_iff_mulVec.mp (h_le (col_mem_colLattice j))
  exact ⟨v, hv⟩

/-- If `U` has entries in `R`, then the lattice of the columns of `B * U` lies in that of the
columns of `B`. -/
lemma colLattice_mul_le (B : Matrix l m A) {U : Matrix m n A} (hU : IsIntMatrix R U) :
    colLattice R (B * U) ≤ colLattice R B := by
  classical
  rw [colLattice_mul]
  exact Submodule.map_mono (colLattice_le fun j i ↦ hU i j)

omit [Fintype m] in
/-- Let `R` be a subring of a commutative ring `A`. The `R`-span `colLattice R B` of the columns of
an `m × n` matrix `B` over `A` is the range of an `R`-linear map from `R ^ n` to `A ^ m`. -/
noncomputable def columnLatticeMap (B : Matrix m n A) : (n → R) →ₗ[R] (m → A) :=
  B.mulVecLin.restrictScalars R ∘ₗ (Algebra.linearMap R A).compLeft n

omit [Fintype m] in
/-- The image of `columnLatticeMap B` is `colLattice R B`, the span over `R` of the
columns of `B`. -/
lemma columnLatticeMap_spec (B : Matrix m n A) :
    let f := columnLatticeMap (R := R) B
    LinearMap.range f = colLattice R B := by
  let coeVec : (n → R) →ₗ[R] (n → A) := (Algebra.linearMap R A).compLeft n
  have h_range : LinearMap.range coeVec = intVectors R n := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨fun i ↦ ⟨v i, hv i⟩, rfl⟩⟩
    rintro ⟨w, rfl⟩ i
    exact (w i).2
  dsimp only [columnLatticeMap]
  rw [LinearMap.range_comp, h_range, colLattice]

/-- Take a square set of columns after clearing the right block of `(0 | Y)`. -/
noncomputable def squareColLatticeMatrix [DecidableEq m] [DecidableEq n]
    (split : ValuationPairOps R) (rows : List (m ⊕ n)) (cols : List m) (Y : Matrix m n A) :
    Matrix m m A :=
  let X : Matrix m (m ⊕ n) A := fromCols 0 Y
  (X * (split.clearColsOfOrder rows cols X .inl).val).toCols₁

/-- With exhaustive orders, the square matrix spans the same column lattice as `Y`. -/
lemma squareColLatticeMatrix_spec [DecidableEq m] [DecidableEq n]
    (split : ValuationPairOps R) (rows : List (m ⊕ n)) (cols : List m)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup) (Y : Matrix m n A) :
    colLattice R (squareColLatticeMatrix split rows cols Y) = colLattice R Y := by
  let X : Matrix m (m ⊕ n) A := fromCols 0 Y
  let V := split.clearColsOfOrder rows cols X .inl
  obtain ⟨hV, h_clear⟩ := split.clearColsOfOrder_spec rows cols hr hc hn X .inl
  let D : Matrix m m A := (X * V.val).toCols₁
  change colLattice R D = colLattice R Y
  have hD : Y * V.1.toBlocks₂₁ = D := by
    ext i j
    simp [D, X, toCols₁, toBlocks₂₁, mul_apply]
  have hY : D * V⁻¹.1.toBlocks₁₂ = Y := by
    ext i j
    have h_cancel : (X * V.1 * V⁻¹.1) i (.inr j) = Y i j := by simp [X, Matrix.mul_assoc]
    have h_zero (b : n) : (X * V.1) i (.inr b) = 0 := h_clear i (.inr b) (by simp)
    rw [← h_cancel, mul_apply, mul_apply, Fintype.sum_sum_type]
    simp [h_zero, D, toCols₁, toBlocks₁₂]
  obtain ⟨hV_int, hV_inv_int⟩ := mem_intGL.1 hV
  refine le_antisymm ?_ ?_
  · rw [← hD]
    exact colLattice_mul_le Y fun i j ↦ hV_int (.inr i) (.inl j)
  · rw [← hY]
    exact colLattice_mul_le D fun i j ↦ hV_inv_int (.inl i) (.inr j)

open MatrixAlgebra.IsValuationPair in
/-- If `R` is a valuation pair, that is, any `a`, `b` in `A` are `R`-multiples of `(1 - e) a + e b`
for some idempotent `e` of `R`, then every finitely generated ideal of `R` is principal. -/
lemma _root_.MatrixAlgebra.IsValuationPair.isBezout (hR : IsValuationPair R) : IsBezout R := by
  refine IsBezout.iff_span_pair_isPrincipal.2 fun a b ↦ ?_
  -- `a` and `b` are multiples of `a - e * (a - b)`, which lies in the ideal they generate
  obtain ⟨e, -, h_le⟩ : ∃ e : R, e.val * e = e ∧
      R ∙ a.1 ⊔ R ∙ b.1 ≤ R ∙ (a.1 - e * (a.1 - b.1)) :=
    hR a b
  have h_mem (c : R) (hc : c.1 ∈ R ∙ (a - e * (a - b) : A)) : c ∈ R ∙ (a - e * (a - b)) := by
    simpa [Submodule.mem_span_singleton, Subtype.ext_iff, Subring.smul_def] using hc
  have ha' : a ∈ R ∙ (a - e * (a - b)) :=
    h_mem a (h_le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have hb' : b ∈ R ∙ (a - e * (a - b)) :=
    h_mem b (h_le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have ha : a ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  have h_gen : a - e * (a - b) ∈ Ideal.span {a, b} :=
    sub_mem ha (Ideal.mul_mem_left _ e (sub_mem ha hb))
  exact ⟨a - e * (a - b), le_antisymm (Ideal.span_le.2 (Set.pair_subset ha' hb'))
    ((Submodule.span_singleton_le_iff_mem _ _).2 h_gen)⟩

end Columns

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- The additive quotient of `M` by its intersection with `colLattice (Ô E) C`.
The name `ExtraColumnIndex` referred to this quotient indexing columns added to a lattice basis. -/
abbrev ColumnLatticeQuotient {n : Type} [Fintype n] (M : Submodule (Ô E) (n → 𝔸f E))
    (C : Matrix n n (𝔸f E)) :=
  M.toAddSubgroup ⧸ (colLattice (Ô E) C).toAddSubgroup.addSubgroupOf M.toAddSubgroup

/-- The column at each coset of the column lattice in `M` is its chosen representative.
The name `extraColumns` referred to these columns extending the span to `M`. -/
noncomputable def cosetRepresentativeColumns {n : Type} [Fintype n] (M : Submodule (Ô E) (n → 𝔸f E))
    (C : Matrix n n (𝔸f E)) : Matrix n (ColumnLatticeQuotient M C) (𝔸f E) :=
  of fun i q ↦ q.out.val i

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- Let `E` be a number field, `𝔸f E` its finite adeles and `Ô E` the integral ones. If an
`Ô E`-submodule `M` of `(𝔸f E) ^ n` contains the `Ô E`-span `colLattice (Ô E) C` of the columns of
`C` with finite index (`submoduleIndex` is not `0`), then `M` is spanned by the columns of `C` and
the columns of `cosetRepresentativeColumns M C`. -/
lemma colLattice_fromCols_cosetRepresentativeColumns {n : Type} [Fintype n] {M : Submodule (Ô E) (n → 𝔸f E)}
    (C : Matrix n n (𝔸f E)) (h_le : colLattice (Ô E) C ≤ M)
    (h_index : submoduleIndex (colLattice (Ô E) C) M ≠ 0) :
    letI : Fintype (ColumnLatticeQuotient M C) := AddSubgroup.fintypeOfIndexNeZero h_index
    colLattice (Ô E) (fromCols C (cosetRepresentativeColumns M C)) = M := by
  classical
  let K : AddSubgroup M.toAddSubgroup := (colLattice (Ô E) C).toAddSubgroup.addSubgroupOf _
  let : Fintype (M.toAddSubgroup ⧸ K) := AddSubgroup.fintypeOfIndexNeZero h_index
  let reps : Matrix n (M.toAddSubgroup ⧸ K) (𝔸f E) := of fun i q ↦ q.out.val i
  change colLattice (Ô E) (fromCols C reps) = M
  refine le_antisymm (colLattice_le ?_) fun v hv ↦ ?_
  · rintro (j | q)
    · exact h_le (col_mem_colLattice j)
    · exact q.out.2
  · obtain ⟨k, hk⟩ : ∃ k : K, (QuotientAddGroup.mk (s := K) ⟨v, hv⟩).out = ⟨v, hv⟩ + k.1 :=
      QuotientAddGroup.mk_out_eq_add K ⟨v, hv⟩
    have h_col : (fromCols C reps).col (.inr (QuotientAddGroup.mk ⟨v, hv⟩)) = v + k :=
      congrArg Subtype.val hk
    have hC_le : colLattice (Ô E) C ≤ colLattice (Ô E) (fromCols C reps) :=
      colLattice_le fun j ↦ col_mem_colLattice (M := fromCols C reps) (.inl j)
    have h_rep : v + k ∈ colLattice (Ô E) (fromCols C reps) := by
      rw [← h_col]
      exact col_mem_colLattice _
    exact (add_mem_cancel_right (hC_le k.2)).1 h_rep

/-- The scalar matrix of the index of a full lattice of integral vectors. -/
noncomputable def indexScalarMatrix {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)}
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) : GL n (𝔸f E) :=
  (Units.mk0 (submoduleIndex M (intVectors (Ô E) n) : E)
    (Nat.cast_ne_zero.2 h_index)).map (algebraMap E (𝔸f E)).toMonoidHom • 1

lemma indexScalarMatrix_spec {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) :
    let C := indexScalarMatrix h_index
    colLattice (Ô E) C.val ≤ M ∧ submoduleIndex (colLattice (Ô E) C.val) M ≠ 0 := by
  let N := submoduleIndex M (intVectors (Ô E) n)
  let C := indexScalarMatrix h_index
  have h_scalar : C.val = (N : 𝔸f E) • 1 := by
    simp [C, indexScalarMatrix, N, Units.smul_def]
  have hC_le : colLattice (Ô E) C.val ≤ M := colLattice_le fun j ↦ by
    have h_col : C.val.col j = N • (Pi.single j 1 : n → 𝔸f E) := by
      rw [h_scalar]
      ext i
      simp [one_apply, Pi.single_apply]
    rw [h_col]
    exact M.toAddSubgroup.nsmul_relIndex_mem (K := (intVectors (Ô E) n).toAddSubgroup)
      (single_mem_intVectors j)
  have hC_index : submoduleIndex (colLattice (Ô E) C.val) (intVectors (Ô E) n) ≠ 0 := by
    have h_int : IsIntMatrix (Ô E) C.val := by
      rw [h_scalar]
      exact .smul (by simp) .one
    rw [← Nat.cast_ne_zero (R := ℝ), submoduleIndex_colLattice_intVectors h_int]
    exact (genIndex_pos C.det).ne'
  have h_index' : submoduleIndex (colLattice (Ô E) C.val) M ≠ 0 :=
    mt (AddSubgroup.relIndex_eq_zero_of_le_right h_le) hC_index
  exact ⟨hC_le, h_index'⟩

open scoped Classical in
/-- The Hermite basis matrix for an integral lattice of finite index. -/
noncomputable def finiteIndexBasisMatrix {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) : Matrix n n (𝔸f E) :=
  let C := indexScalarMatrix h_index
  letI := AddSubgroup.fintypeOfIndexNeZero (indexScalarMatrix_spec h_le h_index).2
  let rows := List.ofFn (Fintype.equivFin (n ⊕ (n ⊕ ColumnLatticeQuotient M C.val))).symm
  let cols := List.ofFn (Fintype.equivFin n).symm
  squareColLatticeMatrix (ValuationPairOps.finAdele (E := E)) rows cols
    (fromCols C.val (cosetRepresentativeColumns M C.val))

lemma finiteIndexBasisMatrix_spec {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) :
    let D := finiteIndexBasisMatrix h_le h_index
    colLattice (Ô E) D = M ∧ IsUnit D := by
  classical
  let C := indexScalarMatrix h_index
  have hC_le := (indexScalarMatrix_spec h_le h_index).1
  have h_index' := (indexScalarMatrix_spec h_le h_index).2
  let : Fintype (ColumnLatticeQuotient M C.val) := AddSubgroup.fintypeOfIndexNeZero h_index'
  let e := Fintype.equivFin (n ⊕ (n ⊕ ColumnLatticeQuotient M C.val))
  let f := Fintype.equivFin n
  let D := finiteIndexBasisMatrix h_le h_index
  have hD : colLattice (Ô E) D = M := by
    refine (squareColLatticeMatrix_spec (ValuationPairOps.finAdele (E := E))
      (List.ofFn e.symm) (List.ofFn f.symm)
      (fun i ↦ List.mem_ofFn.2 (e.symm.surjective i))
      (fun i ↦ List.mem_ofFn.2 (f.symm.surjective i))
      (List.nodup_ofFn.2 f.symm.injective)
      (fromCols C.val (cosetRepresentativeColumns M C.val))).trans ?_
    exact colLattice_fromCols_cosetRepresentativeColumns C.val hC_le h_index'
  have h_range := range_mulVecLin_le_of_colLattice_le (hC_le.trans hD.ge)
  refine ⟨hD, Matrix.mulVec_surjective_iff_isUnit.1 fun w ↦ ?_⟩
  exact h_range (Matrix.mulVec_surjective_iff_isUnit.2 C.isUnit w)

/-- The invertible basis matrix of a full sublattice of the integral vectors. -/
noncomputable def finiteIndexBasis {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) : GL n (𝔸f E) :=
  GeneralLinearGroup.mk'' (finiteIndexBasisMatrix h_le h_index)
    ((Matrix.isUnit_iff_isUnit_det _).1 (finiteIndexBasisMatrix_spec h_le h_index).2)

lemma colLattice_finiteIndexBasis {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) :
    colLattice (Ô E) (finiteIndexBasis h_le h_index).val = M :=
  (finiteIndexBasisMatrix_spec h_le h_index).1

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. If an `Ô E`-submodule `M` of the module `intVectors (Ô E) n` of vectors in
`(𝔸f E) ^ n` with entries in `Ô E` has finite index, then it has a basis: it is the `Ô E`-span
`colLattice` of the columns of a matrix that is invertible over `𝔸f E`. -/
lemma exists_colLattice_eq_of_submoduleIndex_ne_zero {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) :
    ∃ A : GL n (𝔸f E), colLattice (Ô E) A.val = M := by
  exact ⟨finiteIndexBasis h_le h_index, colLattice_finiteIndexBasis h_le h_index⟩

end Filling
end PoincareMap

end
