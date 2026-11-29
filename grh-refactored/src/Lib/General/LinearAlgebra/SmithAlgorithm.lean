module

public import Lib.General.LinearAlgebra.PairSplit

/-! # Smith diagonalization with explicit pivot coefficients -/

@[expose] public section

namespace New.ValuationPairOps

open Matrix Matrix.GeneralLinearGroup Submodule

variable {A n : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- Left and right integral transformations and a matrix of coefficients of their pivot.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
structure SmithPivot (n : Type*) (R : Type*) [CommRing R] [Fintype n] [DecidableEq n] where
  /-- The left transformation. -/
  left : GL n R
  /-- The right transformation. -/
  right : GL n R
  /-- The matrix of coefficients. During the sweep it describes the original entries. -/
  coeff : Matrix n n R

/-- Apply the left and right transformations over the ambient ring. -/
def SmithPivot.transform (q : SmithPivot n R) (y : Matrix n n A) : Matrix n n A :=
  (q.left.map R.subtype).val * y * (q.right.map R.subtype).val

/-- Combine two invertible matrices componentwise using an idempotent switch. Both the matrix
and its inverse are patched entrywise.
Rewritten from `New.IsValuationPair.directed_span_pivot`. -/
def smithPatch {e : R} (he : e * e = e) (a b : GL n R) : GL n R :=
  let patch (X Y : Matrix n n R) := e • Y + (1 - e) • X
  have h (X Y X' Y' : Matrix n n R) (hx : X * X' = 1) (hy : Y * Y' = 1) :
      patch X Y * patch X' Y' = 1 := by
    simp only [patch, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hx, hy]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    have he' : (e : A) * e = e := congrArg Subtype.val he
    linear_combination
      ((2 : A) * ((1 : Matrix n n R) i j : A) - ((X * Y') i j : A) - ((Y * X') i j : A)) * he'
  ⟨patch a.val b.val, patch a⁻¹.val b⁻¹.val, h _ _ _ _ a.val_inv b.val_inv,
    h _ _ _ _ a.inv_val b.inv_val⟩

/-- The entries of a patch over the ambient ring. -/
private lemma smithPatch_map {e : R} (he : e * e = e) (a b : GL n R) :
    ((smithPatch he a b).map R.subtype).val =
      (e : A) • (b.map R.subtype).val + (1 - (e : A)) • (a.map R.subtype).val := by
  ext i j
  simp [smithPatch]

/-- Add one original matrix entry to the pivot sweep and update earlier coefficients.
Rewritten from `New.IsValuationPair.directed_span_pivot`. -/
def smithPivotStep (split : ValuationPairOps R) (y : Matrix n n A) (p : n)
    (q : SmithPivot n R) (ij : n × n) : SmithPivot n R :=
  let s := split (q.transform y p p) (y ij.1 ij.2)
  ⟨smithPatch s.idem q.left (swap R p ij.1), smithPatch s.idem q.right (swap R p ij.2),
    fun i j ↦ if (i, j) = ij then s.z else s.x * q.coeff i j⟩

/-- Patching the left and right factors with the same idempotent patches the pivot entries. -/
private lemma smithPatch_entry {e : R} (he : e * e = e)
    (a a' b b' : GL n R) (y : Matrix n n A) (p : n) :
    (((smithPatch he a b).map R.subtype).val * y *
      ((smithPatch he a' b').map R.subtype).val) p p =
      ((a.map R.subtype).val * y * (a'.map R.subtype).val) p p -
        (e : A) * (((a.map R.subtype).val * y * (a'.map R.subtype).val) p p -
          ((b.map R.subtype).val * y * (b'.map R.subtype).val) p p) := by
  rw [smithPatch_map (e := e) he a, smithPatch_map (e := e) he a']
  have he' : (e : A) * e = e := congrArg Subtype.val he
  have hcross : (e : A) * (1 - (e : A)) = 0 := by linear_combination -he'
  have hcross' : (1 - (e : A)) * (e : A) = 0 := by rw [mul_comm, hcross]
  have hcompl : (1 - (e : A)) * (1 - (e : A)) = 1 - (e : A) := by
    linear_combination he'
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, ← mul_assoc, he', hcross, hcross', hcompl,
    zero_mul, zero_add, add_zero]
  ring

/-- The explicit patch supplies the original directedness of the pivot spans.
Rewritten from `New.IsValuationPair.directed_span_pivot`. -/
lemma directed_smithPatch (split : ValuationPairOps R) (y : Matrix n n A) (p : n) :
    Directed (· ≤ ·) fun c : GL n R × GL n R ↦
      R ∙ ((c.1.map R.subtype).val * y * (c.2.map R.subtype).val) p p := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩
  let x := ((a.map R.subtype).val * y * (a'.map R.subtype).val) p p
  let z := ((b.map R.subtype).val * y * (b'.map R.subtype).val) p p
  let s := split x z
  refine ⟨(smithPatch s.idem a b, smithPatch s.idem a' b'), ?_, ?_⟩
  · change R ∙ x ≤ R ∙ _
    rw [smithPatch_entry (e := s.e) s.idem]
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_span_singleton.2 ⟨s.x, by
        change (s.x : A) * (x - (s.e : A) * (x - z)) = x
        exact (mul_comm _ _).trans s.left_eq.symm⟩)
  · change R ∙ z ≤ R ∙ _
    rw [smithPatch_entry (e := s.e) s.idem]
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_span_singleton.2 ⟨s.z, by
        change (s.z : A) * (x - (s.e : A) * (x - z)) = z
        exact (mul_comm _ _).trans s.right_eq.symm⟩)

/-- The transformed pivot is the switched generator. -/
private lemma smithPivotStep_pivot (split : ValuationPairOps R) (y : Matrix n n A) (p : n)
    (q : SmithPivot n R) (ij : n × n) :
    let a := q.transform y p p
    let b := y ij.1 ij.2
    (split.smithPivotStep y p q ij).transform y p p = a - (split a b).e.val * (a - b) := by
  let s := split (q.transform y p p) (y ij.1 ij.2)
  change (((smithPatch s.idem q.left (swap R p ij.1)).map R.subtype).val * y *
    ((smithPatch s.idem q.right (swap R p ij.2)).map R.subtype).val) p p =
      q.transform y p p - (s.e : A) * (q.transform y p p - y ij.1 ij.2)
  rw [smithPatch_entry (e := s.e) s.idem q.left q.right, GeneralLinearGroup.map_swap,
    GeneralLinearGroup.map_swap]
  change _ - (s.e : A) * (_ - (Matrix.swap A p ij.1 * y * Matrix.swap A p ij.2) p p) = _
  rw [Matrix.mul_swap_apply_left, Matrix.swap_mul_apply_left]
  rfl

/-- Sweep the supplied candidates, keeping coefficients of their original entries.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
def smithPivotSweep (split : ValuationPairOps R) (y : Matrix n n A) (p : n)
    (entries : List (n × n)) : SmithPivot n R :=
  entries.foldl (split.smithPivotStep y p) ⟨1, 1, 0⟩

/-- The partial coefficient table describes all entries already visited. -/
private lemma smithPivotSweep_spec (split : ValuationPairOps R) (y : Matrix n n A) (p : n)
    (entries : List (n × n)) :
    let q := split.smithPivotSweep y p entries
    ∀ ij ∈ entries, y ij.1 ij.2 = (q.transform y p p) * (q.coeff ij.1 ij.2 : A) := by
  induction entries using List.reverseRecOn with
  | nil => simp
  | append_singleton entries ij ih =>
    let q := split.smithPivotSweep y p entries
    let s := split (q.transform y p p) (y ij.1 ij.2)
    dsimp only
    intro x hx
    have heq : split.smithPivotSweep y p (entries ++ [ij]) = split.smithPivotStep y p q ij := by
      simp [q, smithPivotSweep, List.foldl_append]
    rw [heq, smithPivotStep_pivot]
    change y x.1 x.2 =
      (_ - (s.e : A) * (_ - _)) * ((if (x.1, x.2) = ij then s.z else s.x * q.coeff x.1 x.2 : R) : A)
    by_cases h : x = ij
    · subst x
      simpa only [Prod.eta, ite_true] using s.right_eq
    · have hx' : x ∈ entries := by simpa [h] using hx
      rw [show (x.1, x.2) = x from Prod.eta _, ite_eq_right h, Subring.coe_mul, ← mul_assoc, ← s.left_eq]
      exact ih x hx'

/-- Find a pivot and the coefficients of the transformed entries using the supplied sweep order.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
def smithPivotOfOrder (split : ValuationPairOps R) (y : Matrix n n A) (p : n)
    (entries : List (n × n)) : SmithPivot n R :=
  let q := split.smithPivotSweep y p entries
  ⟨q.left, q.right, q.left.val * q.coeff * q.right.val⟩

/-- The returned table expresses every transformed entry as a multiple of the computed pivot.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
lemma smithPivotOfOrder_spec (split : ValuationPairOps R) (y : Matrix n n A) (p : n)
    (entries : List (n × n)) (h : ∀ ij, ij ∈ entries) :
    let q := split.smithPivotOfOrder y p entries
    ∀ i j, (q.coeff i j : A) * q.transform y p p = q.transform y i j := by
  let q := split.smithPivotSweep y p entries
  dsimp only
  intro i j
  have hy : y = q.transform y p p • q.coeff.map R.subtype :=
    ext fun r s ↦ split.smithPivotSweep_spec y p entries (r, s) (h (r, s))
  change (((q.left.val * q.coeff * q.right.val) i j : R) : A) * q.transform y p p =
    q.transform y i j
  have hh : q.transform y =
      q.transform y p p • ((q.left.val * q.coeff * q.right.val).map R.subtype) := by
    conv_lhs => unfold SmithPivot.transform; rw [hy]
    simp only [Matrix.map_mul, val_map_apply, mul_smul_comm, smul_mul_assoc]
  simpa [mul_comm] using (congrFun₂ hh i j).symm

/-- Enumerate pairs of finite indices in row-major order. -/
def smithEntries (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap (fun i ↦ (List.finRange m).map (fun j ↦ (i, j)))

/-- Compute a pivot in lexicographic order of the original entries.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
def smithPivotFin {m : ℕ} (split : ValuationPairOps R) (y : Matrix (Fin m) (Fin m) A)
    (p : Fin m) : SmithPivot (Fin m) R :=
  split.smithPivotOfOrder y p (smithEntries m)

/-- The finite pivot and coefficient table satisfy the original divisibility conclusion.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
lemma smithPivotFin_spec {m : ℕ} (split : ValuationPairOps R) (y : Matrix (Fin m) (Fin m) A)
    (p : Fin m) :
    let q := split.smithPivotFin y p
    ∀ i j, (q.coeff i j : A) * q.transform y p p = q.transform y i j :=
  split.smithPivotOfOrder_spec y p _ (by rintro ⟨i, j⟩; simp [smithEntries])


/-- The left triangular block matrix with the given column and lower diagonal block. -/
def smithLower {k : Type*} [Fintype k] [DecidableEq k] (c : Matrix k PUnit.{1} R)
    (K : GL k R) : GL (PUnit.{1} ⊕ k) R :=
  ⟨fromBlocks 1 0 c K.val, fromBlocks 1 0 (-K⁻¹.val * c) K⁻¹.val,
    by simp [fromBlocks_multiply, ← Matrix.mul_assoc K.val],
    by simp [fromBlocks_multiply]⟩

/-- The right triangular block matrix with the given row and lower diagonal block. -/
def smithUpper {k : Type*} [Fintype k] [DecidableEq k] (r : Matrix PUnit.{1} k R)
    (l : GL k R) : GL (PUnit.{1} ⊕ k) R :=
  ⟨fromBlocks 1 r 0 l.val, fromBlocks 1 (-r * l⁻¹.val) 0 l⁻¹.val,
    by simp [fromBlocks_multiply, add_comm],
    by simp [fromBlocks_multiply, Matrix.mul_assoc]⟩

/-- The zero index, followed by all successor indices. -/
def smithIndex (m : ℕ) : PUnit.{1} ⊕ Fin m ≃ Fin (m + 1) :=
  ((Equiv.sumComm PUnit.{1} (Fin m)).trans (Equiv.optionEquivSumPUnit (Fin m)).symm).trans
    (finSuccEquiv m).symm

/-- The first block is reindexed to zero. -/
private lemma smithIndex_left (m : ℕ) (i : PUnit.{1}) : smithIndex m (.inl i) = 0 := by
  simp [smithIndex]

/-- The residual block with a specified pivot and indexing equivalence.
Rewritten from `New.exists_eq_mul_diagonal_mul_of_pivot_dvd`. -/
def smithTailOfEquiv {k : Type*} (e : PUnit.{1} ⊕ k ≃ n) (M : Matrix n n A)
    (w : Matrix n n R) : Matrix k k A :=
  let p := e (.inl PUnit.unit)
  fun i j ↦ M (e (.inr i)) (e (.inr j)) - (w (e (.inr i)) p : A) * M p (e (.inr j))

/-- The residual block after eliminating the zero row and column.
Rewritten from `New.exists_eq_mul_diagonal_mul_of_pivot_dvd`. -/
def smithTail {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
    (w : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) A :=
  smithTailOfEquiv (smithIndex m) M w

/-- A two-sided integral diagonal factorization.
Rewritten from `New.IsValuationPair.smith_normal_form`. -/
structure SmithFactors (n : Type*) (R A : Type*) [CommRing R] [Fintype n] [DecidableEq n] where
  /-- The factor left of the diagonal. -/
  left : GL n R
  /-- The factor right of the diagonal. -/
  right : GL n R
  /-- The entries of the diagonal. -/
  diag : n → A

/-- The product represented by a diagonal factorization. -/
def SmithFactors.product (f : SmithFactors n R A) : Matrix n n A :=
  (f.left.map R.subtype).val * diagonal f.diag * (f.right.map R.subtype).val

/-- Reindex both integral factors and the diagonal. -/
def SmithFactors.reindex {o : Type*} [Fintype o] [DecidableEq o] (f : SmithFactors n R A)
    (e : n ≃ o) : SmithFactors o R A :=
  ⟨reindexGL e f.left, reindexGL e f.right, f.diag ∘ e.symm⟩

/-- The product is relabelled by the same equivalence. -/
lemma SmithFactors.product_reindex {o : Type*} [Fintype o] [DecidableEq o]
    (f : SmithFactors n R A) (e : n ≃ o) :
    (f.reindex e).product = Matrix.reindex e e f.product := by
  simp [SmithFactors.reindex, SmithFactors.product, ← submatrix_mul_equiv _ _ _ e.symm,
    submatrix_map, submatrix_diagonal_equiv]

/-- Assemble the pivot and the factorization of the residual block at the given indexing split.
Rewritten from `New.exists_eq_mul_diagonal_mul_of_pivot_dvd`. -/
def smithAssembleOfEquiv {k : Type*} [Fintype k] [DecidableEq k] (e : PUnit.{1} ⊕ k ≃ n)
    (M : Matrix n n A) (w : Matrix n n R) (f : SmithFactors k R A) : SmithFactors n R A :=
  let p := e (.inl PUnit.unit)
  (⟨smithLower (fun i _ ↦ w (e (.inr i)) p) f.left,
    smithUpper (fun _ j ↦ w p (e (.inr j))) f.right,
    Sum.elim (fun _ : PUnit.{1} ↦ M p p) f.diag⟩ : SmithFactors (PUnit.{1} ⊕ k) R A).reindex e

/-- The assembled factors multiply to the input matrix at the specified indexing split.
Rewritten from `New.exists_eq_mul_diagonal_mul_of_pivot_dvd`. -/
lemma smithAssembleOfEquiv_spec {k : Type*} [Fintype k] [DecidableEq k]
    (e : PUnit.{1} ⊕ k ≃ n) (M : Matrix n n A) (w : Matrix n n R) (f : SmithFactors k R A)
    (hw : ∀ i j, (w i j : A) * M (e (.inl PUnit.unit)) (e (.inl PUnit.unit)) = M i j)
    (ht : smithTailOfEquiv e M w = f.product) :
    M = (smithAssembleOfEquiv e M w f).product := by
  let p := e (.inl PUnit.unit)
  change ∀ i j, (w i j : A) * M p p = M i j at hw
  let c : Matrix k PUnit.{1} A := fun i _ ↦ w (e (.inr i)) p
  let r : Matrix PUnit.{1} k A := fun _ j ↦ w p (e (.inr j))
  let K := (f.left.map R.subtype).val
  let L := (f.right.map R.subtype).val
  rw [smithAssembleOfEquiv, SmithFactors.product_reindex]
  apply (reindex e.symm e.symm).injective
  simp only [reindex_apply, Equiv.symm_symm, submatrix_submatrix, Equiv.symm_comp_self,
    submatrix_id_id]
  let lower := smithLower (fun i _ ↦ w (e (.inr i)) p) f.left
  let upper := smithUpper (fun _ j ↦ w p (e (.inr j))) f.right
  have hlower : (lower.map R.subtype).val = fromBlocks 1 0 c K := by
    ext (i | i) (j | j) <;> simp [lower, smithLower, c, K, fromBlocks]
  have hupper : (upper.map R.subtype).val = fromBlocks 1 r 0 L := by
    ext (i | i) (j | j) <;> simp [upper, smithUpper, r, L, fromBlocks]
  change M.submatrix e e = (lower.map R.subtype).val *
    diagonal (Sum.elim (fun _ : PUnit.{1} ↦ M p p) f.diag) * (upper.map R.subtype).val
  rw [hlower, hupper]
  rw [← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  ext (i | i) (j | j)
  · cases i
    cases j
    simp [p, fromBlocks]
  · cases i
    rw [submatrix_apply, fromBlocks_apply₁₂, diagonal_mul]
    exact (hw p (e (.inr j))).symm.trans (mul_comm _ _)
  · cases j
    rw [submatrix_apply, fromBlocks_apply₂₁, mul_diagonal]
    exact (hw (e (.inr i)) p).symm
  · rw [submatrix_apply, fromBlocks_apply₂₂, Matrix.add_apply]
    have hc : ((c * diagonal (fun _ : PUnit.{1} ↦ M p p)) * r) i j =
        (w (e (.inr i)) p : A) * (M p p * (w p (e (.inr j)) : A)) := by
      rw [mul_apply, Fintype.sum_unique, mul_diagonal]
      exact mul_assoc _ _ _
    rw [hc]
    have hij := congrFun₂ ht i j
    change M (e (.inr i)) (e (.inr j)) - (w (e (.inr i)) p : A) * M p (e (.inr j)) =
      (K * diagonal f.diag * L) i j at hij
    rw [← hij, ← hw p (e (.inr j))]
    ring

/-- Assemble at zero for `Fin` indices.
Rewritten from `New.exists_eq_mul_diagonal_mul_of_pivot_dvd`. -/
def smithAssemble {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
    (w : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (f : SmithFactors (Fin m) R A) :
    SmithFactors (Fin (m + 1)) R A :=
  smithAssembleOfEquiv (smithIndex m) M w f

/-- The assembled finite factors multiply to the input matrix.
Rewritten from `New.exists_eq_mul_diagonal_mul_of_pivot_dvd`. -/
lemma smithAssemble_spec {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
    (w : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (f : SmithFactors (Fin m) R A)
    (hw : ∀ i j, (w i j : A) * M 0 0 = M i j) (ht : smithTail M w = f.product) :
    M = (smithAssemble M w f).product :=
  smithAssembleOfEquiv_spec (smithIndex m) M w f
    (by simpa only [smithIndex_left] using hw) ht

/-- The block assembly supplies the old assembly conclusion for a pivot at any index.
Rewritten from `New.exists_eq_mul_diagonal_mul_of_pivot_dvd`. -/
lemma exists_smithAssemble {M : Matrix n n A} {p : n} {w : n → n → R}
    (hw : ∀ i j, (w i j : A) * M p p = M i j)
    {k l : GL {i : n // i ≠ p} R} {d : {i : n // i ≠ p} → A}
    (ht : (M - of fun i : n ↦ w i p • M p).toBlock (· ≠ p) (· ≠ p) =
      (k.map R.subtype).val * diagonal d * (l.map R.subtype).val) :
    ∃ (lower upper : GL n R) (D : n → A),
      M = (lower.map R.subtype).val * diagonal D * (upper.map R.subtype).val := by
  let e : PUnit.{1} ⊕ {i : n // i ≠ p} ≃ n :=
    ((Equiv.sumComm PUnit.{1} {i : n // i ≠ p}).trans
      (Equiv.optionEquivSumPUnit {i : n // i ≠ p}).symm).trans (Equiv.optionSubtypeNe p)
  let f : SmithFactors {i : n // i ≠ p} R A := ⟨k, l, d⟩
  let result := smithAssembleOfEquiv e M w f
  have hp : e (.inl PUnit.unit) = p := by simp [e]
  have hi (i : {i : n // i ≠ p}) : e (.inr i) = i.val := by simp [e]
  have ht' : smithTailOfEquiv e M w = f.product := by
    change smithTailOfEquiv e M w = (k.map R.subtype).val * diagonal d * (l.map R.subtype).val
    rw [← ht]
    ext i j
    simp [smithTailOfEquiv, hp, hi, Matrix.toBlock, Subring.smul_def]
  exact ⟨result.left, result.right, result.diag, smithAssembleOfEquiv_spec e M w f
    (by simpa only [hp] using hw) ht'⟩

/-- Compute a Smith diagonal factorization by recursion on the size.
Rewritten from `New.IsValuationPair.smith_normal_form`. -/
def smithFin (split : ValuationPairOps R) : (m : ℕ) →
    Matrix (Fin m) (Fin m) A → SmithFactors (Fin m) R A
  | 0, _ => ⟨1, 1, 0⟩
  | m + 1, y =>
    let q := split.smithPivotFin y 0
    let M := q.transform y
    let f := smithAssemble M q.coeff (smithFin split m (smithTail M q.coeff))
    ⟨q.left⁻¹ * f.left, f.right * q.right⁻¹, f.diag⟩

/-- The finite Smith output factors the input. Its outer factors are over the coefficient ring.
Rewritten from `New.IsValuationPair.smith_normal_form`. -/
lemma smithFin_spec (split : ValuationPairOps R) (m : ℕ) (y : Matrix (Fin m) (Fin m) A) :
    y = (split.smithFin m y).product := by
  induction m with
  | zero => exact ext fun i _ ↦ i.elim0
  | succ m ih =>
    let q := split.smithPivotFin y 0
    let M := q.transform y
    let f := smithAssemble M q.coeff (split.smithFin m (smithTail M q.coeff))
    have hf : M = f.product := smithAssemble_spec _ _ _
      (split.smithPivotFin_spec y 0) (ih _)
    change y = ((q.left⁻¹ * f.left).map R.subtype).val * diagonal f.diag *
      ((f.right * q.right⁻¹).map R.subtype).val
    let a := q.left.map R.subtype
    let b := q.right.map R.subtype
    calc
      y = a⁻¹.val * M * b⁻¹.val := by
        change y = a⁻¹.val * (a.val * y * b.val) * b⁻¹.val
        rw [← Matrix.mul_assoc a⁻¹.val, ← Matrix.mul_assoc a⁻¹.val, Units.inv_mul, one_mul,
          Matrix.mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hf]; simp [a, b, SmithFactors.product, Matrix.mul_assoc]

/-- Apply Smith diagonalization using a supplied indexing equivalence.
Rewritten from `New.IsValuationPair.smith_normal_form`. -/
def smithOfEquiv {m : ℕ} (split : ValuationPairOps R) (e : Fin m ≃ n) (y : Matrix n n A) :
    SmithFactors n R A :=
  let f := split.smithFin m (y.submatrix e e)
  f.reindex e

/-- The factors from the supplied indexing equivalence factor the original matrix.
Rewritten from `New.IsValuationPair.smith_normal_form`. -/
lemma smithOfEquiv_spec {m : ℕ} (split : ValuationPairOps R) (e : Fin m ≃ n)
    (y : Matrix n n A) : y = (split.smithOfEquiv e y).product := by
  rw [smithOfEquiv, SmithFactors.product_reindex, ← split.smithFin_spec]
  simp [reindex_apply, submatrix_submatrix]

/-- The computed Smith factors imply the original existence conclusion.
Rewritten from `New.IsValuationPair.smith_normal_form`. -/
lemma exists_smithOfEquiv {m : ℕ} (split : ValuationPairOps R) (e : Fin m ≃ n)
    (y : Matrix n n A) :
    ∃ᵉ (k ∈ intGL n R) (k' ∈ intGL n R) (d : n → A), y = k.val * diagonal d * k'.val :=
  let f := split.smithOfEquiv e y
  ⟨f.left.map R.subtype, ⟨f.left, rfl⟩, f.right.map R.subtype, ⟨f.right, rfl⟩, f.diag,
    split.smithOfEquiv_spec e y⟩

/-- The legacy Smith conclusion for arbitrary finite indices, using an enumeration
only within the existence proof.
Rewritten from `New.IsValuationPair.smith_normal_form`. -/
lemma exists_smith (split : ValuationPairOps R) (y : Matrix n n A) :
    ∃ᵉ (k ∈ intGL n R) (k' ∈ intGL n R) (d : n → A), y = k.val * diagonal d * k'.val :=
  Trunc.induction_on (Fintype.truncEquivFin n) (fun e ↦ split.exists_smithOfEquiv e.symm y)

/-- The legacy pivot existence conclusion, for any enumeration of all entries.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
lemma exists_smithPivotOfOrder (split : ValuationPairOps R) (y : Matrix n n A) (p : n)
    (entries : List (n × n)) (h : ∀ ij, ij ∈ entries) :
    ∃ a b : GL n R, ∀ i j : n, ∃ w : R,
      w * ((a.map R.subtype).val * y * (b.map R.subtype).val) p p =
        ((a.map R.subtype).val * y * (b.map R.subtype).val) i j :=
  let q := split.smithPivotOfOrder y p entries
  ⟨q.left, q.right, fun i j ↦ ⟨q.coeff i j, split.smithPivotOfOrder_spec y p entries h i j⟩⟩

/-- Under the coefficient operation, the pivot existence theorem requires no particular order.
The list representative is eliminated only into the existential proposition.
Rewritten from `New.IsValuationPair.exists_pivot_dvd`. -/
lemma exists_smithPivot (split : ValuationPairOps R) (y : Matrix n n A) (p : n) :
    ∃ a b : GL n R, ∀ i j : n, ∃ w : R,
      w * ((a.map R.subtype).val * y * (b.map R.subtype).val) p p =
        ((a.map R.subtype).val * y * (b.map R.subtype).val) i j := by
  refine Trunc.induction_on (Fintype.truncEquivFin (n × n)) fun e ↦ ?_
  exact split.exists_smithPivotOfOrder y p ((List.finRange _).map e.symm)
    (fun ij ↦ List.mem_map.2 ⟨e ij, by simp, e.symm_apply_apply ij⟩)

end New.ValuationPairOps
