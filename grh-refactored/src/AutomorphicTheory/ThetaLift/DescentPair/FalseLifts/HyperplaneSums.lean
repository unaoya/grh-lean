module

public import AutomorphicTheory.ThetaLift.Weil.Periods.DescentVanishing -- shake: keep
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.DescentPair.ChosenGLRep

/-!
# Block calculations and hyperplane sums

## Relation to the literature

Source: undetermined. The criterion uses sums over hyperplanes in the residue data.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

open PoincareMap

open FiniteGL

noncomputable section

namespace ThetaLift

open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

section Blocks

variable {R R' r n : Type} [CommRing R] [CommRing R'] [Fintype r] [DecidableEq n] (ι : r ↪ n)

omit [Fintype r] in
/-- The rows `ι` of the matrix `inclMatrix R ι = (1, 0)ᵀ` form the identity matrix. -/
lemma submatrix_inclMatrix [DecidableEq r] [Fintype n] : (inclMatrix R ι).submatrix ι id = 1 := by
  rw [← inclMatrix_transpose_mul, inclMatrix_transpose_mul_self]

/-- The vector `inclMatrix R ι *ᵥ μ = (μ, 0)` has the entry `μ b` at the index `ι b`. -/
lemma inclMatrix_mulVec_apply_embedding [DecidableEq r] (μ : r → R) (b : r) :
    (inclMatrix R ι *ᵥ μ) (ι b) = μ b := by
  simp [mulVec, dotProduct, one_apply]

lemma inclMatrix_mulVec_apply_of_notMem_range (μ : r → R) {a : n} (ha : a ∉ Set.range ι) :
    (inclMatrix R ι *ᵥ μ) a = 0 := by
  simp only [mulVec, dotProduct, inclMatrix_apply_of_notMem_range ι ha, zero_mul, Finset.sum_const_zero]

/-- The row `inclMatrix R ι *ᵥ μ`, which is `μ` at the indices `ι` and `0` elsewhere, times `x`
equals `μ` times the rows `ι` of `x`, that is, `μ ᵥ* x.submatrix ι id`. -/
lemma inclMatrix_mulVec_vecMul [Fintype n] (μ : r → R) (x : Matrix n r R) :
    (inclMatrix R ι *ᵥ μ) ᵥ* x = μ ᵥ* x.submatrix ι id := by
  rw [← vecMul_transpose, vecMul_vecMul, inclMatrix_transpose_mul]

/-- The square matrix `(u' 0; u'' 1)`: its columns `ι` are the columns of `u`, and its other columns
are those of the identity matrix. -/
def completeColumns (u : Matrix n r R) : Matrix n n R :=
  1 + (u - inclMatrix R ι) * (inclMatrix R ι)ᵀ

/-- The columns `ι` of `(u' 0; u'' 1)` are the columns of `u`. -/
lemma completeColumns_mul_inclMatrix [DecidableEq r] [Fintype n] (u : Matrix n r R) :
    completeColumns ι u * inclMatrix R ι = u := by
  simp [completeColumns, Matrix.add_mul, Matrix.mul_assoc]

/-- The determinant of `completeColumns ι u = (u' 0; u'' 1)` is that of `u' = u.submatrix ι id`, the
block of the rows `ι` of `u`. -/
lemma det_completeColumns [DecidableEq r] [Fintype n] (u : Matrix n r R) :
    (completeColumns ι u).det = (u.submatrix ι id).det := by
  rw [completeColumns, det_one_add_mul_comm, Matrix.mul_sub, inclMatrix_transpose_mul_self,
    add_sub_cancel, inclMatrix_transpose_mul]

/-- Outside the inserted columns the completion has the entries of the identity matrix. -/
lemma completeColumns_apply_outside
    (u : Matrix n r R) (a : n) {b : n} (hb : b ∉ Set.range ι) :
    completeColumns ι u a b = (1 : Matrix n n R) a b := by
  have h_zero (c : r) : inclMatrix R ι b c = 0 := inclMatrix_apply_of_notMem_range ι hb c
  simp only [completeColumns, Matrix.add_apply, mul_apply, transpose_apply, h_zero, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- The upper right block of the completion is zero. -/
lemma completeColumns_apply_of_notMem [DecidableEq r]
    (u : Matrix n r R) (a : r) {b : n} (hb : b ∉ Set.range ι) :
    completeColumns ι u (ι a) b = 0 := by
  rw [completeColumns_apply_outside ι u _ hb, one_apply, ite_eq_right (fun h ↦ hb ⟨a, h⟩)]

lemma map_completeColumns (f : R →+* R') (u : Matrix n r R) :
    (completeColumns ι u).map f = completeColumns ι (u.map f) := by
  ext a b
  simp [completeColumns, mul_apply, one_apply, apply_ite f]

variable [Fintype n]

omit [Fintype r] in
lemma vecMul_inclMatrix (l : n → R) : l ᵥ* inclMatrix R ι = l ∘ ι := by
  ext b
  simp [vecMul, dotProduct, one_apply]

/-- The matrix `h_v = (1 + v λ, v λ'; 0, 1)` of a column `v` and a row `l = (λ, λ')`, where `λ` has
the entries of `l` indexed by `ι` and `λ'` has the other entries. Formerly `rowShear`, this
is the identity plus the outer product of the zero-extended column with `l`. -/
def oneAddEmbeddedOuterProduct (v : r → R) (l : n → R) : Matrix n n R := 1 + vecMulVec (inclMatrix R ι *ᵥ v) l

lemma oneAddEmbeddedOuterProduct_mul_eq_self_of_vecMul_eq_zero {v : r → R} {l : n → R} {x : Matrix n r R}
    (hlx : l ᵥ* x = 0) :
    oneAddEmbeddedOuterProduct ι v l * x = x := by
  ext a b
  simp [oneAddEmbeddedOuterProduct, Matrix.add_mul, vecMulVec_mul, hlx, vecMulVec_apply]

/-- The matrix `oneAddEmbeddedOuterProduct ι v l` is block upper triangular with first block `1 + v λ`, where
`λ = l ∘ ι`. -/
lemma oneAddEmbeddedOuterProduct_mul_inclMatrix [DecidableEq r] (v : r → R) (l : n → R) :
    oneAddEmbeddedOuterProduct ι v l * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι)) := by
  simp [oneAddEmbeddedOuterProduct, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul, mul_vecMulVec, vecMul_inclMatrix]

/-- The matrix `oneAddEmbeddedOuterProduct ι v l` is `1 + (v, 0)ᵀ l`, the identity plus the product of the column `v`,
extended by zero along `ι`, with the row `l`. If `l` vanishes outside the range of `ι`, it is block
lower triangular with first block `1 + v λ`, where `λ = l ∘ ι` and `inclMatrix R ι = (1, 0)ᵀ`. -/
lemma transpose_oneAddEmbeddedOuterProduct_mul_inclMatrix [DecidableEq r] (v : r → R) {l : n → R}
    (hl : ∀ a : n, a ∉ Set.range ι → l a = 0) :
    (oneAddEmbeddedOuterProduct ι v l)ᵀ * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι))ᵀ := by
  have h_col : (inclMatrix R ι *ᵥ v) ᵥ* inclMatrix R ι = v := by
    rw [inclMatrix_mulVec_vecMul, submatrix_inclMatrix, vecMul_one]
  have h_row : inclMatrix R ι *ᵥ (l ∘ ι) = l := by
    ext a
    obtain ⟨b, rfl⟩ | ha : a ∈ Set.range ι ∨ a ∉ Set.range ι := Classical.em _
    · simp [inclMatrix_mulVec_apply_embedding]
    · rw [inclMatrix_mulVec_apply_of_notMem_range ι _ ha, hl a ha]
  calc
    _ = inclMatrix R ι + vecMulVec l v := by simp [oneAddEmbeddedOuterProduct, Matrix.add_mul, vecMulVec_mul, h_col]
    _ = _ := by simp [Matrix.mul_add, mul_vecMulVec, h_row]

/-- The determinant of `oneAddEmbeddedOuterProduct ι v l` is that of its first block `1 + v λ`, where `λ = l ∘ ι`. -/
lemma det_oneAddEmbeddedOuterProduct [DecidableEq r] (v : r → R) (l : n → R) :
    (oneAddEmbeddedOuterProduct ι v l).det = (1 + vecMulVec v (l ∘ ι)).det := by
  simp [oneAddEmbeddedOuterProduct, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_mulVec,
    vecMul_inclMatrix]

omit [Fintype n] in
lemma map_oneAddEmbeddedOuterProduct (f : R →+* R') (v : r → R) (l : n → R) :
    (oneAddEmbeddedOuterProduct ι v l).map f = oneAddEmbeddedOuterProduct ι (f ∘ v) (f ∘ l) := by
  ext a b
  simp [oneAddEmbeddedOuterProduct, mulVec, dotProduct, vecMulVec_apply, one_apply, apply_ite f]

end Blocks

section Hyperplane

variable {k r : Type} [Field k] [Fintype r] [DecidableEq r]

/-- The group of the invertible matrices `1 + v λ`, for a given row `λ = l` and all columns `v`. -/
def hyperplaneGroup (l : r → k) : Subgroup (GL r k) where
  carrier := {s : GL r k | ∃ v : r → k, s.val = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + s.val *ᵥ v', ?_⟩
    rw [Units.val_mul, hv', mul_add, mul_one, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(s⁻¹.val *ᵥ v), ?_⟩
    rw [neg_vecMulVec, ← mul_vecMulVec, eq_add_neg_iff_add_eq, ← s.inv_mul, hv, mul_add, mul_one]

lemma mem_hyperplaneGroup {l : r → k} {s : GL r k} :
    s ∈ hyperplaneGroup l ↔ ∃ v : r → k, (s : Matrix r r k) = 1 + vecMulVec v l := .rfl

/-- Over a finite field the group of the invertible `1 + v λ` is finite. -/
instance [Finite k] (l : r → k) : Fintype (hyperplaneGroup l) := .ofFinite _

/-- If the row `λ = l` is not zero and `χ ≠ 1`, the sum of `χ(det s)⁻¹` over the invertible matrices
`s = 1 + v λ` is zero. -/
lemma sum_inv_det_hyperplaneGroup_eq_zero [Finite k] {χ : MulChar k ℂ} (hχ : χ ≠ 1) {l : r → k}
    (hl : l ≠ 0) : ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det = 0 := by
  -- The determinant `1 + λ v` is a homomorphism onto `kˣ`, so `χ⁻¹ ∘ det` is not trivial.
  let f : hyperplaneGroup l →* ℂ := χ⁻¹.toMonoidHom.comp
    (detMonoidHom.comp ((Units.coeHom (Matrix r r k)).comp (hyperplaneGroup l).subtype))
  have f_apply (s : hyperplaneGroup l) : f s = χ⁻¹ ((s : GL r k) : Matrix r r k).det := rfl
  refine sum_hom_units_eq_zero f fun hf : f = 1 ↦ ?_
  obtain ⟨τ, hτ⟩ : ∃ τ : kˣ, χ⁻¹ τ ≠ 1 := MulChar.ne_one_iff.1 (inv_ne_one.2 hχ)
  obtain ⟨b, hb⟩ : ∃ b : r, l b ≠ 0 := Function.ne_iff.1 hl
  let v : r → k := Pi.single b ((τ.val - 1) / l b)
  have h_det : (1 + vecMulVec v l).det = τ := by
    simp [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, v, mul_div_cancel₀ _ hb]
  let s : hyperplaneGroup l := ⟨.mk'' (1 + vecMulVec v l) (by simp [h_det]), v, rfl⟩
  have hs : f s = χ⁻¹ τ := by rw [f_apply, GeneralLinearGroup.val_mk'', h_det]
  exact hτ (by simp [← hs, hf])

open scoped Classical in
/-- The hyperplane sum `hyperplaneSum χ l` has the coefficient `χ(det s)⁻¹` at the invertible
matrices `s = 1 + v λ` for the row `λ = l`, and `0` elsewhere. -/
lemma coeff_hyperplaneSum_eq_ite [Finite k] (χ : MulChar k ℂ) (l : r → k) (s : GL r k) :
    (hyperplaneSum χ l).coeff s =
      if s ∈ hyperplaneGroup l then χ⁻¹ (s : Matrix r r k).det else 0 := by
  simp [hyperplaneSum, mem_hyperplaneGroup]

/-- The hyperplane sum `∑ χ(det s)⁻¹ s` over the invertible `s = 1 + v λ` is `1` for the zero row
`λ = 0`. -/
lemma hyperplaneSum_zero [Finite k] (χ : MulChar k ℂ) : hyperplaneSum χ (0 : r → k) = 1 := by
  ext s
  obtain rfl | hs := eq_or_ne s 1
  · simp [hyperplaneSum]
  · simp [hyperplaneSum, hs, MonoidAlgebra.one_def]

/-- In a representation `σ`, the hyperplane sum of a row `λ = l` acts as `∑ χ(det s)⁻¹ σ(s)` over
the invertible matrices `s = 1 + v λ`. -/
lemma asAlgebraHom_hyperplaneSum [Finite k] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL r k) V) (χ : MulChar k ℂ) (l : r → k) (y : V) :
    σ.asAlgebraHom (hyperplaneSum χ l) y =
      ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det • σ (s : GL r k) y := by
  classical
  have : Fintype (GL r k) := .ofFinite _
  calc _ = ∑ s : GL r k, (hyperplaneSum χ l).coeff s • σ s y := by simp [asAlgebraHom_eq_sum]
    _ = ∑ s : GL r k with s ∈ hyperplaneGroup l, χ⁻¹ (s : Matrix r r k).det • σ s y := by
      simp [coeff_hyperplaneSum_eq_ite, sum_filter]
    _ = _ := sum_subtype _ (fun s ↦ mem_filter_univ s) _

end Hyperplane

end ThetaLift

end
