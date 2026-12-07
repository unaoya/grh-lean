module

public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteForm
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm

/-!
# Completing primitive columns to an integral invertible matrix

For a split indexing equivalence `e : b ⊕ a ≃ n`, the first columns of `k ∈ GL n R`
are those indexed by `b`. Over a valuation pair, Hermite form shows that a block of
columns is the first block of an integral invertible matrix exactly when the block
is integral with an integral left inverse.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra

namespace MatrixAlgebra.IsValuationPair
end MatrixAlgebra.IsValuationPair
namespace MatrixAlgebra.ValuationPairOps
end MatrixAlgebra.ValuationPairOps

@[expose] public section

noncomputable section

namespace MatrixAlgebra

open Matrix Function

variable {R a b n : Type} [CommRing R]
  [Fintype n] [DecidableEq n] (O : Subring R) {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

/-- For `k` invertible and the indices split by `e : b ⊕ a ≃ n`, the rows of `k⁻¹` indexed by the
block `a`. -/
abbrev invLastRows : Matrix a n R := k⁻¹.val.submatrix (e ∘ Sum.inr) id

/-- For `k` invertible and the indices split by `e : b ⊕ a ≃ n`, the columns of `k` indexed by the
block `b`. -/
abbrev firstCols : Matrix n b R := k.val.submatrix id (e ∘ Sum.inl)

variable {O}

/-- For `k ∈ GL n R` and the indices split as `b ⊕ a`, the rows of `k⁻¹` indexed by `b`. -/
abbrev invFirstRows : Matrix b n R := k⁻¹.val.submatrix (e ∘ Sum.inl) id

/-- The rows `b` of `k⁻¹` form a left inverse of the columns `b` of `k`. -/
lemma invFirstRows_mul_firstCols [DecidableEq b] : invFirstRows e k * firstCols e k = 1 := by
  simp [← submatrix_mul, ← ext_iff, Matrix.one_apply]

omit [DecidableEq n] in
/-- Let `y` be primitive over `O`, that is, integral with an integral left inverse. Then `y * x` is
primitive if and only if `x` is. -/
lemma IsPrimitiveMatrix.mul_iff [DecidableEq a] [Fintype b] [DecidableEq b]
    {x : Matrix b a R} (hy_prim : IsPrimitiveMatrix O y) :
    IsPrimitiveMatrix O (y * x) ↔ IsPrimitiveMatrix O x := by
  obtain ⟨hy, L, hL_int, hL⟩ := hy_prim
  refine ⟨fun ⟨hyx, M, hM_int, hM⟩ ↦ ?_, fun ⟨hx, M, hM_int, hM⟩ ↦ ?_⟩
  · -- `x = L * (y * x)` is integral, and `M * y` is a left inverse of `x`
    have hx : L * (y * x) = x := by rw [← L.mul_assoc, hL, Matrix.one_mul]
    exact ⟨by simpa only [hx] using hL_int.mul hyx, M * y, hM_int.mul hy, by rwa [M.mul_assoc]⟩
  · -- `M * L` is a left inverse of `y * x`
    exact ⟨hy.mul hx, M * L, hM_int.mul hL_int, by simp [← L.mul_assoc, hL, hM, Matrix.mul_assoc]⟩

/-- A block of columns of a matrix in `GL n O` is primitive over `O`. -/
lemma isPrimitiveMatrix_firstCols [DecidableEq b] {k : GL n R} (hk : k ∈ intGL n O) :
    IsPrimitiveMatrix O (firstCols e k) :=
  -- `invFirstRows e k` is an integral left inverse.
  ⟨fun i j ↦ (mem_intGL.1 hk).1 i (e (Sum.inl j)), invFirstRows e k,
    fun i j ↦ (mem_intGL.1 hk).2 (e (Sum.inl i)) j, invFirstRows_mul_firstCols e k⟩

variable [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- For `g ∈ GL b O`, `f ∈ GL a O` and `k ∈ GL n O`, the matrices `firstCols e k * g` and
`f * invLastRows e k` come from one `j ∈ GL n O`, with `det j * det f = det k * det g`. -/
lemma exists_firstCols_eq_mul (O : Subring R) (g : GL b R) (hg : g ∈ intGL b O) (f : GL a R)
    (hf : f ∈ intGL a O) (hk : k ∈ intGL n O) :
    ∃ j ∈ intGL n O,
      firstCols e j = firstCols e k * g.val ∧
      invLastRows e j = f.val * invLastRows e k ∧
      j.val.det * f.val.det = k.val.det * g.val.det := by
  -- Multiply `k` on the right by the block diagonal matrix `d` with blocks `g` and `f⁻¹`.
  let d : GL n R := reindexGL e (blockGL (g, f⁻¹))
  have hd : d ∈ intGL n O := by simp_all [d, mem_intGL, reindex_equiv e, ← map_inv]
  refine ⟨k * d, mul_mem hk hd, ?_, ?_, by simp [d, mul_assoc, Ring.inverse_mul_cancel]⟩ <;>
    simp [d, mul_apply, reindex_equiv e, ← map_inv, ← ext_iff]

omit [DecidableEq a] [Fintype a] in
open scoped Classical in
/-- The set of the matrices `firstCols e k` (columns `b` of `k`) with `k ∈ GL n O` is stable under
right multiplication by `GL b O`. -/
lemma exists_mul_eq_firstCols_iff [Finite a] {g : GL b R} (hg : g ∈ intGL b O) :
    (∃ k ∈ intGL n O, y * g.val = firstCols e k) ↔ ∃ k ∈ intGL n O, y = firstCols e k := by
  let : Fintype a := Fintype.ofFinite a
  refine ⟨fun ⟨k, hk, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨j, hj, hj_cols, -⟩ := exists_firstCols_eq_mul e k O g⁻¹ (inv_mem hg) 1 (one_mem _) hk
    exact ⟨j, hj, by simp [hj_cols, ← hy]⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, hj, hj_cols, -⟩ := exists_firstCols_eq_mul e k O g hg 1 (one_mem _) hk
    exact ⟨j, hj, hj_cols.symm⟩

omit [DecidableEq a] [Fintype a] in
open scoped Classical in
private lemma exists_firstCols_iff_of_hermite [Finite a]
    (h_hermite : ∃ᵉ (k ∈ intGL n O) (D : Matrix b b R),
      D.BlockTriangular (fun _ ↦ 0) ∧ y = firstCols e k * D ∧
        k⁻¹.val.submatrix (Embedding.inl.trans e.toEmbedding) id * y = D) :
    (∃ k ∈ intGL n O, y = firstCols e k) ↔ IsPrimitiveMatrix O y := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact isPrimitiveMatrix_firstCols e hk
  -- Hermite form: `y = firstCols e k * D` with `k` integral and `D` square.
  obtain ⟨k, hk, D, -, rfl : y = firstCols e k * D, -⟩ := h_hermite
  -- The square factor `D` is primitive, so it is an element `g` of `GL b O`.
  obtain ⟨g, hg, rfl⟩ := isPrimitiveMatrix_iff.1 ((isPrimitiveMatrix_firstCols e hk).mul_iff.1 hy)
  -- The factor `g` is absorbed into the basis.
  exact (exists_mul_eq_firstCols_iff e (inv_mem hg)).1 ⟨k, hk, by simp [Matrix.mul_assoc]⟩

open MatrixAlgebra.IsValuationPair in
omit [DecidableEq a] [Fintype a] [Fintype b] in
open scoped Classical in
/-- If the subring `O` of `R` satisfies `MatrixAlgebra.IsValuationPair` (any two elements `u`, `v` of `R` are
`O`-multiples of `(1 - ε) u + ε v` for an idempotent `ε` of `O`), then an `n × b` matrix `y` is the
block of the columns `b` of an element of `GL n O` exactly when `y` has entries in `O` and a left
inverse over `O`.
With explicit splitting operations, `ValuationPairOps.exists_firstCols_iff` gives the same
characterization. -/
lemma _root_.MatrixAlgebra.IsValuationPair.exists_firstCols_iff [Finite a] [Finite b]
    (hO : IsValuationPair O) : (∃ k ∈ intGL n O, y = firstCols e k) ↔ IsPrimitiveMatrix O y := by
  let : Fintype b := Fintype.ofFinite b
  exact exists_firstCols_iff_of_hermite e (hO.hermite (Embedding.inl.trans e.toEmbedding) y)

open MatrixAlgebra.ValuationPairOps in
omit [DecidableEq a] [Fintype a] [Fintype b] in
open scoped Classical in
/-- Use Hermite factors from a supplied valuation pair operation to complete the first columns. -/
lemma _root_.MatrixAlgebra.ValuationPairOps.exists_firstCols_iff [Finite a] [Finite b]
    (split : ValuationPairOps O) : (∃ k ∈ intGL n O, y = firstCols e k) ↔ IsPrimitiveMatrix O y := by
  let : Fintype b := Fintype.ofFinite b
  exact exists_firstCols_iff_of_hermite e (split.exists_hermite (Embedding.inl.trans e.toEmbedding) y)

end MatrixAlgebra

end
