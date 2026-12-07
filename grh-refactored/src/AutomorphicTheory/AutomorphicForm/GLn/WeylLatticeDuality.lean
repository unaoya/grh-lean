module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.SchurNorm
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import Foundations.LinearAlgebra.General.LinearAlgebra.MatrixNormBounds
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurTableauBasis

/-!
# Integral duality for Weyl lattices

The Hodge star on column fillings induces an integral isometry of the two Weyl lattices. Jacobi's
identity relates complementary minors of an invertible matrix to minors of its inverse transpose.

## Relation to the literature

Source: variant of known. W. Fulton and J. Harris, *Representation Theory* (1991), §15.5;
D. Grinberg, *An Introduction to Algebraic Combinatorics*, Theorem 6.4.48. Here duality is realised
by unimodular isometries for products of general linear groups.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace DiscreteSeries.IsHCParam
end DiscreteSeries.IsHCParam
namespace AutomorphicForm.Rows
end AutomorphicForm.Rows

@[expose] public section

open Weil


namespace AutomorphicForm

/-!
## A unimodular isometry between the Weyl lattices of dual weights

Coordinates refer to the basis `SchurModule.nablaBasis` of products of minors, indexed by
`SchurModule.WeylIndexFamily`, and `SchurModule.weylGram` is the Gram matrix. Throughout, `rankAt n τ` is `|n_τ|`,
the number of rows at `τ`, and `e'` is the enumeration `e` reversed. The diagrams `κ` and `κ'` are
complementary if `κ'_τ(h) = κ_τ(|n_τ| - h)` for `1 ≤ h < |n_τ|`. Basis tensors are indexed by
`SchurModule.ColumnFilling`, and the Weyl modules lie in the tensors through `SchurModule.fillingMatrix`.
-/

section Duality

open ComplexOrder Finset Matrix MvPolynomial «GL» SetLike Equiv

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ, Fintype (n τ)]
  [∀ τ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- Jacobi's formula for complementary minors: split the indices by `ρ` and permute the rows by
`π`; for invertible `A`, the minor of `A` on the second part is, up to the sign of `π`,
`det A` times the minor of `A⁻¹ᵀ` on the first part. -/
private lemma GL.sign_mul_det_complementary_minor {R m a b : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {A : Matrix m m R} (hA : IsUnit A.det)
    (ρ : a ⊕ b ≃ m) (π : Equiv.Perm m) :
    π.sign * (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by
  -- Multiply `B`, the rearranged `A`, by `M`, whose columns are columns of `B⁻¹` on the first part
  -- and unit vectors on the second; `M` and `B * M` are block triangular.
  let B : Matrix (a ⊕ b) (a ⊕ b) R := (A.submatrix π id).submatrix ρ ρ
  let M : Matrix (a ⊕ b) (a ⊕ b) R := ((A⁻¹ᵀ.submatrix (π ∘ ρ ∘ .inl) ρ).fromRows (fromCols 0 1))ᵀ
  have hB : B.det = π.sign * A.det := by rw [det_submatrix_equiv_self, det_permute]
  have hM : M.det = (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by
    rw [det_transpose, ← (submatrix _ _ ρ).fromCols_toCols, fromRows_fromCols_eq_fromBlocks,
      det_fromBlocks_zero₂₁, det_one, mul_one]
    rfl
  have hBM : B * M = fromBlocks 1 B.toBlocks₁₂ 0 (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)) := by
    ext (s | s) (t | t)
    · simp [B, M, transpose_fromRows, hA, Matrix.one_apply]
    · simp [B, M, mul_apply, toBlocks₁₂, Matrix.one_apply]
    · simp [B, M, transpose_fromRows, hA]
    · simp [B, M, mul_apply, toBlocks₁₂, Matrix.one_apply]
  have h_det : (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det = B.det * M.det := by
    rw [← det_mul, hBM, det_fromBlocks_zero₂₁, det_one, one_mul]
  -- The sign of `π` squares to `1`.
  rw [h_det, hB, hM, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
    one_mul]

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- Put a family of square matrices in the enumerated columns of an array. -/
noncomputable def GL.arrayOfSquarePart {R : Type} [CommRing R]
    (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (A : ∀ τ : Φ, Matrix (n τ) (n τ) R) : (Σ τ : Φ, n τ) × ℕ → R :=
  fun ⟨⟨τ, b⟩, t⟩ ↦ ∑ a with e τ a = t, A τ b a

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
omit [Fintype Φ] [∀ τ, DecidableEq (n τ)] in
/-- The square part of the array constructed from a family of matrices is that family. -/
private lemma GL.squarePart_arrayOfSquarePart {R : Type} [CommRing R]
    (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (A : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    squarePart e (arrayOfSquarePart e A) = A := by
  let : ∀ τ, DecidableEq (n τ) := fun τ ↦ Classical.decEq (n τ)
  ext τ b a
  simp [arrayOfSquarePart, squarePart, Fin.val_inj, filter_eq']

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- The value at `(τ, 0)` of the weight of the diagram `κ` counts the columns of height `h` with
`0 < h < N τ`; the factor `min 1 h` drops the term `h = 0`. -/
private lemma GL.diagramWeight_zero_eq_sum_min_mul (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (τ : Φ) :
    diagramWeight N κ (τ, 0) = ∑ h : Fin (N τ), min 1 (h : ℕ) * κ τ h := by
  have h_Ioo : Ioo 0 (N τ) = {h ∈ range (N τ) | 0 < h} := by grind
  rw [diagramWeight_apply, h_Ioo, sum_filter, sum_range]
  refine sum_congr rfl ?_
  rintro ⟨_ | h, -⟩ - <;> simp

variable [DecidableEq Φ]

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
private lemma GL.map_intCast_mul {R a b c : Type*} [CommRing R] [Fintype b] (A : Matrix a b ℤ)
    (B : Matrix b c ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- If `c'` counts the columns of the diagram complementary to that of `c`, then `c` counts those
of the diagram complementary to that of `c'`. -/
lemma GL.complementary_columns_symm {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) : ∀ h ∈ Ico 1 N, c h = c' (N - h) := by
  intro h hh
  rw [hc _ (by grind), Nat.sub_sub_self (mem_Ico.1 hh).2.le]

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- A product over the columns of a diagram with `c h` columns of height `h < N` may be taken over
those of the complementary diagram, which has `c' h = c (N - h)` columns of height `h`: the factors
of matching columns agree, and the factors of empty columns are `1`. -/
private lemma GL.prod_columns_eq_prod_complementary {M : Type*} [CommMonoid M] {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) (f : ∀ h : Fin N, Fin (c h) → M)
    (f' : ∀ h : Fin N, Fin (c' h) → M)
    (h_match : ∀ (h h' : Fin N) (j : Fin (c h)) (j' : Fin (c' h')),
      (h : ℕ) + h' = N → (j : ℕ) = j' → f h j = f' h' j')
    (h_empty : ∀ (h : Fin N) (j : Fin (c h)), (h : ℕ) = 0 → f h j = 1)
    (h_empty' : ∀ (h : Fin N) (j : Fin (c' h)), (h : ℕ) = 0 → f' h j = 1) :
    ∏ h : Fin N, ∏ j : Fin (c h), f h j = ∏ h : Fin N, ∏ j : Fin (c' h), f' h j := by
  -- Negation in `Fin N` fixes the height `0` and sends a positive height `h` to `N - h`.
  refine prod_equiv (.neg _) (by simp) ?_
  rintro ⟨_ | h, hh⟩ -
  · simp [Fin.neg_def, h_empty, h_empty']
  · let h' : Fin N := -⟨h + 1, hh⟩
    have h_neg : (h' : ℕ) = N - (h + 1) := by simp [h', Fin.neg_def, Nat.mod_eq_of_lt, hh.pos]
    have h_card : c (h + 1) = c' h' := by rw [h_neg, complementary_columns_symm hc _ (by grind)]
    exact Fintype.prod_equiv (finCongr h_card) _ _ fun j ↦ h_match ⟨h + 1, hh⟩ h' j _ (by grind) rfl

/-- The increasing sequence of the indices outside an increasing sequence. -/
noncomputable def columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    IncreasingMap N b :=
  have h_card : #(univ.image I.val)ᶜ = b := by
    simp [card_compl, card_image_of_injective _ I.property.injective, ← hab]
  ⟨(univ.image I.val)ᶜ.orderEmbOfFin h_card, OrderEmbedding.strictMono _⟩

lemma range_columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    Set.range (columnComplement hab I).val = (Set.range I.val)ᶜ := by
  simp [columnComplement]

private lemma columnComplement_injective {N a b : ℕ} (hab : a + b = N) :
    (columnComplement hab : IncreasingMap N a → IncreasingMap N b).Injective := by
  intro I I' h_eq
  refine Subtype.ext ((I.property.range_inj_of_wellFoundedLT I'.property).1 (compl_injective ?_))
  rw [← range_columnComplement hab, ← range_columnComplement hab, h_eq]

/-- Split the column numbering into the last `a` columns in reverse order and the first `b`. -/
def complementaryMinorColumnEquiv {m : Type*} {N a b : ℕ}
    (hab : a + b = N) (e : m ≃ Fin N) : Fin a ⊕ Fin b ≃ m :=
  ((Equiv.refl (Fin a)).sumCongr Fin.revPerm).trans
    (((finSumFinEquiv.trans (finCongr hab)).trans Fin.revPerm).trans e.symm)

/-- Join a row sequence and its increasing complement. The inverse looks up the row in the two
sequences. -/
noncomputable def complementaryMinorRowEquiv {N a b : ℕ} (hab : a + b = N)
    (I : IncreasingMap N a) : Fin a ⊕ Fin b ≃ Fin N :=
  let f := Sum.elim I.val (columnComplement hab I).val
  have h_bij : f.Bijective := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp [hab]⟩
    change (Sum.elim I.val (columnComplement hab I).val).Surjective
    rw [← Set.range_eq_univ, Set.Sum.elim_range, range_columnComplement, Set.union_compl_self]
  ⟨f, Fintype.bijInv h_bij, Fintype.leftInverse_bijInv h_bij, Fintype.rightInverse_bijInv h_bij⟩

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- The sign of the permutation between the split column and row orders in Jacobi's formula. -/
noncomputable def GL.columnComplementSign {m : Type*} [Fintype m] [DecidableEq m] {N a b : ℕ}
    (hab : a + b = N) (e pos : m ≃ Fin N) (I : IncreasingMap N a) : ℤˣ :=
  Equiv.Perm.sign ((complementaryMinorColumnEquiv hab e).symm.trans
    ((complementaryMinorRowEquiv hab I).trans pos.symm))

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- Jacobi's identity with the sign of the two numberings and the given row sequence. -/
private lemma GL.columnComplementSign_spec {m : Type*} [Fintype m] [DecidableEq m] {N a b : ℕ}
    (hab : a + b = N) (e pos : m ≃ Fin N) (I : IncreasingMap N a)
    {R : Type} [CommRing R] {A : Matrix m m R} (hA : IsUnit A.det) :
    (columnComplementSign hab e pos I : ℤ) * (A.submatrix (pos.symm ∘ (columnComplement hab I).val)
        (e.symm ∘ Fin.castLE (Nat.le_of_add_left_le hab.le))).det =
      A.det * (A⁻¹ᵀ.submatrix (pos.symm ∘ I.val)
        (e.symm ∘ Fin.rev ∘ Fin.castLE (Nat.le_of_add_right_le hab.le))).det := by
  let ρ := complementaryMinorColumnEquiv hab e
  have h_inl (t : Fin a) : ρ (.inl t) = e.symm (Fin.castLE (by omega) t).rev := by
    simp [ρ, complementaryMinorColumnEquiv, Fin.ext_iff]
  have h_inr (t : Fin b) : ρ (.inr t) = e.symm (Fin.castLE (by omega) t) := by
    have h_index : N - (a + (b - (t + 1)) + 1) = t := by omega
    simp [ρ, complementaryMinorColumnEquiv, Fin.ext_iff, h_index]
  let I' := columnComplement hab I
  let σ := (complementaryMinorRowEquiv hab I).trans pos.symm
  let π : Equiv.Perm m := ρ.symm.trans σ
  have h_rows (s : Fin a ⊕ Fin b) : π (ρ s) = pos.symm (Sum.elim I.val I'.val s) := by
    simp [π, σ, complementaryMinorRowEquiv, I']
  change ((π.sign : ℤ) : R) * _ = _
  have h_jacobi : π.sign * (A.submatrix (pos.symm ∘ I'.val) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (pos.symm ∘ I.val) (ρ ∘ Sum.inl)).det := by
    simpa [Function.comp_def, h_rows] using sign_mul_det_complementary_minor hA ρ π
  simpa only [Function.comp_def, h_inl, h_inr] using h_jacobi

/-- For complementary diagrams `κ`, `κ'`, the filling of `κ'` whose column of height `h' > 0` is the
complement of the matching column of `T`, of height `|n_τ| - h'`. Columns of height `0` are
empty. -/
noncomputable def fillingComplement
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) : ColumnFilling n κ' :=
  fun (τ : Φ) (h' : Fin (rankAt n τ)) (j : Fin (κ' τ h')) ↦
  if h_zero : (h' : ℕ) = 0 then ⟨Fin.elim0 ∘ Fin.cast h_zero, fun s ↦ (Fin.cast h_zero s).elim0⟩
  else columnComplement (a := rankAt n τ - h') (Nat.sub_add_cancel h'.is_le')
    (T τ ⟨rankAt n τ - h', by omega⟩
      (Fin.cast (hκ τ h' (mem_Ico.2 ⟨Nat.pos_of_ne_zero h_zero, h'.isLt⟩)) j))

omit [Fintype Φ] [DecidableEq Φ] [∀ τ, DecidableEq (n τ)] in
/-- The column `j` of height `h'` of the complementary filling is the complement of the column `j`
of height `h`, when `h + h' = |n_τ|`. -/
private lemma fillingComplement_apply
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) {τ : Φ} {h h' : Fin (rankAt n τ)} {j : Fin (κ τ h)}
    {j' : Fin (κ' τ h')} (hh : (h : ℕ) + h' = rankAt n τ) (hj : (j : ℕ) = j') :
    fillingComplement hκ T τ h' j' = columnComplement hh (T τ h j) := by
  obtain ⟨h, h_lt⟩ := h
  obtain ⟨j, j_lt⟩ := j
  obtain rfl : h = rankAt n τ - h' := Nat.eq_sub_of_add_eq hh
  obtain rfl : j = j' := hj
  exact dite_eq_right (by omega)

omit [Fintype Φ] [DecidableEq Φ] [∀ τ, DecidableEq (n τ)] in
/-- For complementary diagrams `κ`, `κ'`, replacing every column by its complement
(`AutomorphicForm.fillingComplement`) is a bijection from the fillings of `κ` to those of `κ'`. -/
private lemma fillingComplement_bijective [Finite Φ]
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    (fillingComplement hκ).Bijective := by
  classical
  let : DecidableEq Φ := Classical.decEq Φ
  let : Fintype Φ := Fintype.ofFinite Φ
  -- It is injective, and so is the map in the other direction; both sets are finite.
  have h_injective {c c' : Φ → ℕ → ℕ}
      (hc : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), c' τ h = c τ (rankAt n τ - h)) :
      (fillingComplement hc : ColumnFilling n c → ColumnFilling n c').Injective := by
    intro T T' hT
    ext τ h j : 3
    by_cases h_zero : (h : ℕ) = 0
    · exact Subtype.ext (funext fun s ↦ (Fin.cast h_zero s).elim0)
    let h' : Fin (rankAt n τ) := ⟨rankAt n τ - h, by omega⟩
    have hh : (h : ℕ) + h' = rankAt n τ := Nat.add_sub_of_le h.is_le'
    have h_card : c τ h = c' τ h' := complementary_columns_symm (hc τ) h (by grind)
    refine columnComplement_injective hh ?_
    rw [← fillingComplement_apply hc T (j' := Fin.cast h_card j) hh rfl, hT,
      fillingComplement_apply hc T' hh rfl]
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨h_injective hκ, le_antisymm ?_ ?_⟩
  · exact Fintype.card_le_of_injective _ (h_injective hκ)
  · exact Fintype.card_le_of_injective _ (h_injective fun τ ↦ complementary_columns_symm (hκ τ))

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- The integer Hodge star on column fillings, given by the column complements and their signs. -/
noncomputable def GL.hodgeStarMatrix (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ :=
  of fun T T' ↦ if fillingComplement hκ T = T' then
    ((∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
      columnComplementSign (Nat.add_sub_of_le h.is_le') (e τ) (rowEquivFin n τ) (T τ h j) ^
        min 1 (h : ℕ) : ℤˣ) : ℤ) else 0

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- The Hodge star is an isometry and transforms the tensors of the inverse transpose by the
determinant factor. -/
private lemma GL.hodgeStarMatrix_spec (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    let P := hodgeStarMatrix e hκ
    Pᵀ * P = 1 ∧
    ∀ (R : Type) [CommRing R] (y z : (Σ τ : Φ, n τ) × ℕ → R),
      (∀ τ : Φ, IsUnit (squarePart e y τ).det) →
      (∀ τ : Φ, squarePart e' z τ = (squarePart e y τ)⁻¹ᵀ) →
      P.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ' *ᵥ weylEval n κ' y =
        (∏ τ : Φ, (squarePart e y τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          fillingMatrixOver R n κ *ᵥ weylEval n κ z := by
  intro P
  let u (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) :=
    columnComplementSign (Nat.add_sub_of_le h.is_le') (e τ) (rowEquivFin n τ) I
  let sign (T : ColumnFilling n κ) : ℤˣ :=
    ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), u τ h (T τ h j) ^ min 1 (h : ℕ)
  have hP : P = of fun T T' ↦ if fillingComplement hκ T = T' then (sign T : ℤ) else 0 := rfl
  refine ⟨?_, fun R _ y z hy hz ↦ ?_⟩
  · ext T T'
    obtain ⟨S, rfl⟩ := (fillingComplement_bijective hκ).surjective T
    obtain ⟨S', rfl⟩ := (fillingComplement_bijective hκ).surjective T'
    simp [hP, mul_apply, one_apply, (fillingComplement_bijective hκ).injective.eq_iff, eq_comm]
  ext T
  -- The minor of an array `x` on the rows listed by a column `I` at `τ`.
  let col (x : (Σ τ : Φ, n τ) × ℕ → R) (τ : Φ) {k : ℕ} (I : IncreasingMap (rankAt n τ) k) : R :=
    eval x (minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val))
  -- Jacobi's formula in one column, read on the arrays of coordinates.
  have h_column (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) :
      (u τ h I : R) * col y τ (columnComplement (Nat.add_sub_of_le h.is_le') I) =
        (squarePart e y τ).det * col z τ I := by
    have h_jacobi := columnComplementSign_spec (Nat.add_sub_of_le h.is_le')
      (e τ) (rowEquivFin n τ) I (hy τ)
    change ((u τ h I : ℤ) : R) * _ = _ at h_jacobi
    rw [← hz τ] at h_jacobi
    simpa [col, RingHom.map_det, submatrix, Matrix.map, minor, squarePart, h_rev, -Fin.val_rev]
      using h_jacobi
  -- The complements of the columns of `T` are the columns of the complementary filling.
  have h_reindex (τ : Φ) :
      ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
          col y τ (columnComplement (Nat.add_sub_of_le h.is_le') (T τ h j)) ^ min 1 (h : ℕ) =
        ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ' τ h), col y τ (fillingComplement hκ T τ h j) := by
    refine prod_columns_eq_prod_complementary (hκ τ) _ _ ?_ (fun h j h_zero ↦ by simp [h_zero]) ?_
    · intro ⟨h, h_lt⟩ ⟨h', h'_lt⟩ j j' (hh : h + h' = rankAt n τ) hj
      obtain rfl : h' = rankAt n τ - h := by omega
      have h_min : min 1 h = 1 := by omega
      simp [h_min, fillingComplement_apply hκ T hh hj]
    · rintro ⟨_, h_lt⟩ j rfl
      simp [col, minor]
  -- An empty minor is `1`, so the exponent `min 1 h` does not change a minor of size `h`.
  have h_empty (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) :
      col z τ I ^ min 1 (h : ℕ) = col z τ I := by
    obtain ⟨_ | h, hh⟩ := h <;> simp [col, minor]
  have h_filling (x : (Σ τ : Φ, n τ) × ℕ → R) {c : Φ → ℕ → ℕ} (S : ColumnFilling n c) :
      eval x (fillingPoly R S) =
        ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (c τ h), col x τ (S τ h j) := by
    simp only [fillingPoly, tableauPoly, map_prod]
    rfl
  calc (P.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ' *ᵥ weylEval n κ' y) T
    _ = (sign T : R) * eval y (fillingPoly R (fillingComplement hκ T)) := by
      simp [hP, mulVec, dotProduct, ← fillingMatrixOver_mulVec_weylEval, apply_ite]
    _ = ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ((squarePart e y τ).det * col z τ (T τ h j)) ^ min 1 (h : ℕ) := by
      simp only [sign, Units.coe_prod, Units.val_pow_eq_pow_val, Int.cast_prod, Int.cast_pow,
        h_filling, ← h_reindex, ← prod_mul_distrib, ← _root_.mul_pow, h_column]
    _ = ((∏ τ : Φ, (squarePart e y τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          fillingMatrixOver R n κ *ᵥ weylEval n κ z) T := by
      simp [fillingMatrixOver_mulVec_weylEval, _root_.mul_pow, h_empty, prod_mul_distrib, ← pow_mul,
        prod_pow_eq_pow_sum, diagramWeight_zero_eq_sum_min_mul, h_filling]

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- Apply the Hodge star on tensors, followed by the integral left inverse of the Weyl embedding. -/
noncomputable def GL.dualityMatrix (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ :=
  fillingMatrixLeftInverse * (hodgeStarMatrix e hκ * fillingMatrix n κ')

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- The star maps one Weyl module to the other. Let `κ`, `κ'` be complementary diagrams and `e'`
the enumeration `e` of the rows reversed. The Hodge star matrix `P` on tensors satisfies `Pᵀ P = 1`
and restricts to `J = dualityMatrix e hκ` along the embeddings `SchurModule.fillingMatrix`. Over any
commutative ring and for every invertible `g`, `J S_κ'(g) ev_e = ∏_τ det (g_τ)^(λ_τ) S_κ(g⁻¹ᵀ) ev_{e'}`. Here `S` is
`SchurModule.schur`, `ev_e` is the evaluation vector at the frame `permArray e`, and `λ_τ` is the value at
`(τ, 0)` of the weight of the diagram `κ`. -/
private lemma GL.dualityMatrix_spec (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    let P := hodgeStarMatrix e hκ
    let J := GL.dualityMatrix e hκ
    Pᵀ * P = 1 ∧
    fillingMatrix n κ * J = P * fillingMatrix n κ' ∧
    ∀ (R : Type) [CommRing R] (g : ∀ τ : Φ, Matrix (n τ) (n τ) R), (∀ τ : Φ, IsUnit (g τ).det) →
      J.map (Int.cast : ℤ → R) *ᵥ schur κ' g *ᵥ weylEval n κ' (permArray e) =
        (∏ τ : Φ, (g τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          schur κ (fun τ : Φ ↦ (g τ)⁻¹ᵀ) *ᵥ weylEval n κ (permArray e') := by
  let P := hodgeStarMatrix e hκ
  obtain ⟨hP, hP_rule⟩ := hodgeStarMatrix_spec e e' h_rev hκ
  let Q := fillingMatrixLeftInverse (n := n) (κ := κ)
  have hQ : Q * fillingMatrix n κ = 1 := fillingMatrixLeftInverse_spec
  have h_left (R : Type) [CommRing R] (v : WeylIndexFamily n κ → R) :
      Q.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ *ᵥ v = v := by
    simp [← map_intCast_mul, hQ]
  have h_tensor (R : Type) [CommRing R] (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
      (hg : ∀ τ : Φ, IsUnit (g τ).det) :
      P.map (Int.cast : ℤ → R) *ᵥ
          fillingMatrixOver R n κ' *ᵥ schur κ' g *ᵥ weylEval n κ' (permArray e) =
        (∏ τ : Φ, (g τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          fillingMatrixOver R n κ *ᵥ schur κ (fun τ : Φ ↦ (g τ)⁻¹ᵀ) *ᵥ
            weylEval n κ (permArray e') := by
    let y := arrayOfSquarePart e g
    let z := arrayOfSquarePart e' fun τ : Φ ↦ (g τ)⁻¹ᵀ
    have hy : squarePart e y = g := squarePart_arrayOfSquarePart e g
    have hz : squarePart e' z = fun τ : Φ ↦ (squarePart e y τ)⁻¹ᵀ := by
      rw [hy]
      exact squarePart_arrayOfSquarePart e' _
    rw [← hy, ← hz, schur_squarePart_mulVec, schur_squarePart_mulVec]
    exact hP_rule R y z (by simpa only [hy] using hg) (congrFun hz)
  refine ⟨hP, ?_, fun R _ g hg ↦ ?_⟩
  · -- Compare both sides over `ℂ` on the vectors `S(g) ev_e`, which span the Weyl module.
    change fillingMatrix n κ * (Q * (P * fillingMatrix n κ')) = P * fillingMatrix n κ'
    refine map_injective (Int.cast_injective (α := ℂ)) (toLin'.injective
      (ext_schur_weylEval e fun g ↦ ?_))
    have hg (τ : Φ) : IsUnit (g τ).val.det := (isUnit_iff_isUnit_det _).1 (g τ).isUnit
    simp only [toLin'_apply, map_intCast_mul, ← mulVec_mulVec, h_tensor ℂ _ hg, mulVec_smul, h_left]
  · change (Q * (P * fillingMatrix n κ')).map (Int.cast : ℤ → R) *ᵥ schur κ' g *ᵥ
      weylEval n κ' (permArray e) = _
    simp only [map_intCast_mul, ← mulVec_mulVec, h_tensor R g hg, mulVec_smul, h_left]

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- For an enumeration `e` of the rows, the integer matrix `J`, from coordinates of weight `κ'` to
those of weight `κ`, identifies the lattice of weight `κ'` with that of weight `κ` composed with
`g ↦ g⁻¹ᵀ` (this is the dual only over `ℚ`, since the Gram matrix is not unimodular): it is
unimodular and isometric for the Gram matrices `SchurModule.weylGram`, sends the evaluation vector at the
frame `e` to that at the reversed frame, and intertwines `g` with its inverse transpose up to a
power of the determinant. -/
structure GL.IsDualIsometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ) : Prop where
  /-- `J` has a two-sided integer inverse. -/
  exists_inv : ∃ K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ, J * K = 1 ∧ K * J = 1
  /-- `J` is an isometry for the Gram matrices: `Jᵀ G_κ J = G_κ'`. -/
  gram_eq : Jᵀ * weylGram n κ * J = weylGram n κ'
  /-- Over a field of characteristic zero, `J` sends the evaluation vector at the frame `e` to
  that at the reversed frame. -/
  mulVec_weylEval (R : Type) [Field R] [CharZero R] :
    J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) =
      weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a).rev)
  /-- Over a field of characteristic zero, `S_κ(g⁻¹ᵀ) J = ∏_τ det (g_τ)^(-d_τ) J S_κ'(g)` for
  invertible `g`, where `S` is `SchurModule.schur` and `d_τ = ∑_{1 ≤ h < |n_τ|} κ_τ(h)`. -/
  equivariant {R : Type} [Field R] [CharZero R] (g : ∀ τ : Φ, GL (n τ) R) :
    schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
      J.map (Int.cast : ℤ → R) * weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- The inverse duality matrix is the same construction with the diagrams exchanged and the
enumeration reversed. -/
noncomputable def GL.inverseDualityMatrix (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ :=
  dualityMatrix (fun τ ↦ (e τ).trans Fin.revPerm) (fun τ ↦ complementary_columns_symm (hκ τ))

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- Suppose `κ' τ h = κ τ (|n_τ| - h)` for `1 ≤ h < |n_τ|` at every place `τ`. Then for every
enumeration `e` of the rows, `J = dualityMatrix e hκ` has the properties `AutomorphicForm.GL.IsDualIsometry`.
It is unimodular and isometric for the Gram matrices, sends the evaluation vector at the frame `e` to that at the reversed frame,
and intertwines `g` with its inverse transpose up to a power of the determinant. This is the
description of the dual of a Weyl module by the Hodge star in each column. -/
lemma GL.dualityMatrix_isometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    let J := GL.dualityMatrix e hκ
    let K := GL.inverseDualityMatrix e hκ
    J * K = 1 ∧ K * J = 1 ∧ IsDualIsometry e J := by
  -- `e'` is the enumeration `e` reversed; reversal is symmetric, and so is the relation `hκ`.
  let e' : ∀ τ, n τ ≃ Fin (rankAt n τ) := fun τ ↦ (e τ).trans Fin.revPerm
  have h_rev (τ : Φ) (a : n τ) : e' τ a = (e τ a).rev := rfl
  -- Up to a power of `det g`, `J` and `K` turn `g` into `g⁻¹ᵀ` on the vectors `S(g) ev`, which
  -- span (`ext_schur_weylEval`); so `J * K = 1`, `K * J = 1` and the rule are checked on these
  -- vectors.
  let P := hodgeStarMatrix e hκ
  let J := GL.dualityMatrix e hκ
  let K := GL.inverseDualityMatrix e hκ
  obtain ⟨hP, hPJ, hJ⟩ := GL.dualityMatrix_spec e e' h_rev hκ
  let hκ' := fun τ ↦ complementary_columns_symm (hκ τ)
  obtain ⟨-, -, hK⟩ := GL.dualityMatrix_spec e' e (by simp [h_rev]) hκ'
  rw [← show J = GL.dualityMatrix e hκ from rfl] at hJ
  rw [← show K = GL.dualityMatrix e' hκ' from rfl] at hK
  -- The exponents of the determinant in `hJ` and `hK` agree.
  have h_exp (τ : Φ) : diagramWeight (rankAt n) κ (τ, 0) = ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo]
  have h_exp' (τ : Φ) : diagramWeight (rankAt n) κ' (τ, 0) = ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp +contextual [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo, hκ, sum_Ico_reflect]
  change fillingMatrix n κ * J = P * fillingMatrix n κ' at hPJ
  -- Identities of integer matrices are checked over `ℂ`.
  have hJK : J * K = 1 := by
    refine map_injective (Int.cast_injective (α := ℂ)) (toLin'.injective (ext_schur_weylEval e' ?_))
    simp +contextual [map_intCast_mul, hJ, hK, h_exp, h_exp',
      GeneralLinearGroup.det_ne_zero, transpose_nonsing_inv, prod_eq_zero_iff]
  have hKJ : K * J = 1 := by
    refine map_injective (Int.cast_injective (α := ℂ)) (toLin'.injective (ext_schur_weylEval e ?_))
    simp +contextual [map_intCast_mul, hJ, hK, h_exp, h_exp',
      GeneralLinearGroup.det_ne_zero, transpose_nonsing_inv, prod_eq_zero_iff]
  have h_ev (R : Type) [Field R] :
      J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') := by
    simpa using hJ R 1
  have h_rule (R : Type) [Field R] [CharZero R] (g : ∀ τ, GL (n τ) R) :
      schur κ (fun τ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
        J.map (Int.cast : ℤ → R) *
          weylRep κ' (fun τ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by
    refine toLin'.injective (ext_schur_weylEval e ?_)
    simp +contextual [hJ, h_exp, Units.smul_def, Matrix.mul_inv_rev, -Nat.cast_sum,
      GeneralLinearGroup.det_ne_zero, weylRep, mul_pow, prod_mul_distrib, smul_smul,
      prod_eq_zero_iff]
  refine ⟨hJK, hKJ, ⟨⟨K, hJK, hKJ⟩, ?_, fun R _ _ ↦ by simpa only [h_rev] using h_ev R, h_rule _⟩⟩
  change Jᵀ * weylGram n κ * J = weylGram n κ'
  -- Isometry: the Gram matrices are restricted from tensors, and `J` is the restriction of `P`,
  -- which has `Pᵀ P = 1`.
  rw [← fillingMatrix_transpose_mul_self, ← fillingMatrix_transpose_mul_self]
  calc Jᵀ * ((fillingMatrix n κ)ᵀ * fillingMatrix n κ) * J
    _ = (fillingMatrix n κ * J)ᵀ * (fillingMatrix n κ * J) := by simp [Matrix.mul_assoc]
    _ = (fillingMatrix n κ')ᵀ * (Pᵀ * P) * fillingMatrix n κ' := by simp [hPJ, Matrix.mul_assoc]
    _ = (fillingMatrix n κ')ᵀ * fillingMatrix n κ' := by rw [hP, Matrix.mul_one]

/-- Let `e'` be the enumeration `e` of the rows reversed, and let `κ'_τ(h) = κ_τ(|n_τ| - h)` for
`1 ≤ h < |n_τ|`. There are integer matrices `J` and `K`, inverse to each other, such that `J` is an
isometry for the Gram matrices `SchurModule.weylGram`, and over every field of characteristic zero `J`
sends the evaluation vector at the frame `e` to that at `e'` and satisfies
`S_κ(g⁻¹ᵀ) J = J W(g)`, where `S` is `SchurModule.schur` and `W = SchurModule.weylRep κ' (-d)` is
`∏_τ det(g_τ)^(-d_τ)` times `S_κ'`, with `d_τ = ∑_{1 ≤ h < |n_τ|} κ_τ(h)`. These are the fields of
`AutomorphicForm.GL.IsDualIsometry` written out. -/
private lemma exists_dual_isometry (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : e' = fun τ : Φ ↦ (e τ).trans Fin.revPerm)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ)
      (K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ),
      J * K = 1 ∧ K * J = 1 ∧
      Jᵀ * weylGram n κ * J = weylGram n κ' ∧
      ∀ (R : Type) [Field R] [CharZero R],
        J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') ∧
        ∀ g : ∀ τ : Φ, GL (n τ) R,
          schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
            J.map (Int.cast : ℤ → R) *
              weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by
  subst h_rev
  obtain ⟨hJK, hKJ, hJ⟩ := GL.dualityMatrix_isometry e hκ
  exact ⟨GL.dualityMatrix e hκ, GL.inverseDualityMatrix e hκ, hJK, hKJ, hJ.gram_eq,
    fun R _ _ ↦ ⟨hJ.mulVec_weylEval R, hJ.equivariant⟩⟩

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
/-- Let the column counts of `κ'` be those of `κ` reversed. Then the hook number
`hookNumber κ' (rankAt n)` of `κ'`, by which the matrix of Fock pairings inverts the Gram matrix of
`κ'`, times the inverse of the Gram matrix of `κ` is an integer matrix. -/
lemma GL.exists_weylGram_mul_eq_hookNumber_dual_smul
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ,
      weylGram n κ * B = hookNumber κ' (rankAt n) • 1 := by
  -- The duality `J` is unimodular and carries the Gram matrix of `κ` to that of `κ'`, which the
  -- matrix `F` of Fock pairings inverts up to the hook number of `κ'`.
  obtain ⟨J, K, hJK, -, h_gram, -⟩ := exists_dual_isometry (rowEquivFin n) _ rfl hκ
  let F : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ') ℤ :=
    of fun i j ↦ fockPairing ℤ (nablaBasis ℤ n κ' i) (nablaBasis ℤ n κ' j)
  have h_fock : weylGram n κ' * F = hookNumber κ' (rankAt n) • 1 := weylGram_mul_fockPairing
  have h_inv : Kᵀ * Jᵀ = 1 := by rw [← transpose_mul, hJK, transpose_one]
  refine ⟨J * F * Jᵀ, ?_⟩
  calc weylGram n κ * (J * F * Jᵀ) = Kᵀ * Jᵀ * weylGram n κ * (J * F * Jᵀ) := by
        rw [h_inv, Matrix.one_mul]
    _ = Kᵀ * (Jᵀ * weylGram n κ * J * F) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = hookNumber κ' (rankAt n) • 1 := by
        rw [h_gram, h_fock, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h_inv]

open MatrixAlgebra.GL NumberFields.GL SchurModule.GL in
omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- The hook number of the dual weight clears denominators. Let `κ'` be `κ` with its column counts
reversed, `κ' τ h = κ τ (|n_τ| - h)` for `1 ≤ h < |n_τ|`, and let `f` be a Borel semi-invariant
polynomial of weight `κ` over a commutative ring `R` (`f ∈ nablaFamily R n κ`). Then
`hookNumber κ' (rankAt n) • f` equals `toPoly n κ ζ = Σ_i (Gζ)_i b_i` for some vector `ζ` of the
Weyl module, where `ζ` has coordinates indexed by `WeylIndexFamily n κ`, `G` is the integer Gram
matrix `weylGram`, `b_i` are the basis minor products `nablaBasis`, and the hook number is the Fock
norm `F(∂)F(0)` of the product `F` of the leading principal `h×h` minors raised to `κ'_τ(h)`. -/
lemma GL.exists_toPoly_eq_hookNumber_dual_smul {R : Type} [CommRing R]
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∃ ζ : WeylIndexFamily n κ → R, toPoly n κ ζ = hookNumber κ' (rankAt n) • f := by
  classical
  -- With `G B = hookNumber • 1` for the Gram matrix `G` and `c` the coordinates of `f` in
  -- `nablaBasis`, take `ζ = B *ᵥ c`.
  obtain ⟨B, hB⟩ := exists_weylGram_mul_eq_hookNumber_dual_smul hκ
  obtain ⟨c, rfl⟩ : f ∈ (nablaCombination κ).range := range_nablaCombination.ge hf
  refine ⟨B.map (↑) *ᵥ c, ?_⟩
  rw [← nablaCombination_weylGramOver_mulVec, mulVec_mulVec, ← map_mul_intCast, hB]
  simp [Matrix.map_intCast, ← C_mul']

end Duality

end AutomorphicForm
