module

public import Lib.General.LinearAlgebra.RowElimination

/-! # Ordered Hermite reduction with explicit row operations -/

@[expose] public section

namespace New.ValuationPairOps

open Matrix Finset

variable {A n k : Type*} [CommRing A] {R : Subring A}
  [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Sort columns by weight, retaining their supplied order at equal weights. -/
def hermiteColumns (cols : List k) (wt : k → ℕ) : List k :=
  cols.mergeSort (fun a b ↦ decide (wt a ≤ wt b))

/-- Rows outside the pivot rows of the processed columns, in their input order. -/
def hermiteRows (rows : List n) (ι : k ↪ n) (s : Finset k) : List n :=
  rows.filter (fun i ↦ decide (i ∉ s.map ι))

/-- The processed columns and the accumulated row transformation.
Rewritten from `New.IsValuationPair.hermite`. -/
def hermiteSweep (split : ValuationPairOps R) (rows : List n) (ι : k ↪ n) (y : Matrix n k A)
    (cols : List k) : Finset k × GL n A :=
  cols.foldl (fun q a ↦
    let s := insert a q.1
    let W := split.clearCol (q.2.val * y) a (ι a) (hermiteRows rows ι s)
    (s, W * q.2)) (∅, 1)

omit [Fintype k] in
/-- The sweep records precisely the columns it has visited. -/
private lemma hermiteSweep_seen (split : ValuationPairOps R) (rows : List n) (ι : k ↪ n)
    (y : Matrix n k A) (cols : List k) :
    (split.hermiteSweep rows ι y cols).1 = cols.toFinset := by
  induction cols using List.reverseRecOn with
  | nil => rfl
  | append_singleton cols a ih =>
    rw [hermiteSweep, List.foldl_append]
    change insert a (split.hermiteSweep rows ι y cols).1 = _
    ext j
    simp [ih]

/-- Partial reduction preserves triangular zeros in all processed columns. -/
private lemma hermiteSweep_spec (split : ValuationPairOps R) (rows : List n) (hr : ∀ i, i ∈ rows)
    (ι : k ↪ n) (y : Matrix n k A) (wt : k → ℕ) (cols : List k) (hn : cols.Nodup)
    (hs : cols.Pairwise (fun a b ↦ wt a ≤ wt b)) :
    let U := (split.hermiteSweep rows ι y cols).2
    U ∈ intGL n R ∧
      ∀ j ∈ cols, ∀ i : n, (∀ b ∈ cols, i = ι b → wt j < wt b) → (U.val * y) i j = 0 := by
  induction cols using List.reverseRecOn with
  | nil => simp [hermiteSweep]
  | append_singleton cols a ih =>
    have hc := List.nodup_append'.1 hn
    have ha : a ∉ cols := fun h ↦ (List.disjoint_left.1 hc.2.2) h (by simp)
    have hab := List.pairwise_append.1 hs
    obtain ⟨hU, hz⟩ := ih hc.1 hab.1
    let U := (split.hermiteSweep rows ι y cols).2
    let t := hermiteRows rows ι (insert a cols.toFinset)
    let W := split.clearCol (U.val * y) a (ι a) t
    have hm (i : n) : i ∈ t ↔ i ∉ (insert a cols.toFinset).map ι := by
      simp [t, hermiteRows, hr]
    obtain ⟨hW, hcol, hkeep⟩ := split.clearCol_spec (U.val * y) a (i₀ := ι a) t
      (fun h ↦ (hm (ι a)).1 h (by simp))
    have heq : (split.hermiteSweep rows ι y (cols ++ [a])).2 = W * U := by
      rw [hermiteSweep, List.foldl_append]
      change split.clearCol (U.val * y) a (ι a)
        (hermiteRows rows ι (insert a (split.hermiteSweep rows ι y cols).1)) * U = _
      rw [hermiteSweep_seen]
    dsimp only
    rw [heq]
    refine ⟨mul_mem hW hU, fun j hj i hi ↦ ?_⟩
    rw [Units.val_mul, Matrix.mul_assoc]
    rcases List.mem_append.1 hj with hj | hj
    · have h₀ : (U.val * y) (ι a) j = 0 :=
        hz j hj _ (fun b hb he ↦ (ha (ι.injective he ▸ hb)).elim)
      have ht (r : n) (hrt : r ∈ t) : (U.val * y) r j = 0 := by
        apply hz j hj r
        intro b hb h
        exact ((hm r).1 hrt (mem_map.2 ⟨b, by simp [hb], h.symm⟩)).elim
      exact (hkeep j h₀ ht i).trans (hz j hj i
        (fun b hb ↦ hi b (List.mem_append_left _ hb)))
    · have hja : j = a := by simpa using hj
      subst j
      apply hcol i
      apply (hm i).2
      intro h
      obtain ⟨b, hb, hbi⟩ := mem_map.1 h
      rw [mem_insert, List.mem_toFinset] at hb
      rcases hb with hba | hb
      · exact (Nat.lt_irrefl (wt a)) (by simpa [hba] using hi b (by simp [hba]) hbi.symm)
      · exact (not_lt_of_ge (hab.2.2 b hb a (by simp)))
          (hi b (List.mem_append_left _ hb) hbi.symm)

/-- The accumulated row operation and the full matrix after performing it.
Rewritten from `New.IsValuationPair.hermite`. -/
def hermiteReductionOfOrder (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (ι : k ↪ n) (y : Matrix n k A) (wt : k → ℕ := 0) : GL n A × Matrix n k A :=
  let Q := (split.hermiteSweep rows ι y (hermiteColumns cols wt)).2
  (Q, Q.val * y)

/-- Hermite factors with explicit row and column enumerations. Equal weights use the given
column order.
Rewritten from `New.IsValuationPair.hermite`. -/
def hermiteOfOrder (split : ValuationPairOps R) (rows : List n) (cols : List k) (ι : k ↪ n)
    (y : Matrix n k A) (wt : k → ℕ := 0) : GL n A × Matrix k k A :=
  let h := split.hermiteReductionOfOrder rows cols ι y wt
  (h.1⁻¹, h.2.submatrix ι id)

/-- The computed Hermite factors have exactly the integral, triangular and product
properties of the original factorization.
Rewritten from `New.IsValuationPair.hermite`. -/
lemma hermiteOfOrder_spec (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols) (hn : cols.Nodup) (ι : k ↪ n)
    (y : Matrix n k A) (wt : k → ℕ := 0) :
    let h := split.hermiteOfOrder rows cols ι y wt
    h.1 ∈ intGL n R ∧ h.2.BlockTriangular wt ∧ y = h.1.val.submatrix id ι * h.2 ∧
      h.1⁻¹.val.submatrix ι id * y = h.2 := by
  let cs := hermiteColumns cols wt
  let U := (split.hermiteSweep rows ι y cs).2
  have hp : cs.Perm cols := List.mergeSort_perm _ _
  have hs : cs.Pairwise (fun a b ↦ wt a ≤ wt b) := by
    simpa [cs, hermiteColumns] using
      List.pairwise_mergeSort (le := fun a b : k ↦ decide (wt a ≤ wt b))
        (by simp; exact fun _ _ _ ↦ Nat.le_trans) (by simp; exact fun _ _ ↦ Nat.le_total _ _) cols
  have hm (j : k) : j ∈ cs := hp.mem_iff.2 (hc j)
  obtain ⟨hU, hz⟩ := split.hermiteSweep_spec rows hr ι y wt cs (hp.nodup_iff.2 hn) hs
  change U⁻¹ ∈ intGL n R ∧ ((U.val * y).submatrix ι id).BlockTriangular wt ∧
    y = U⁻¹.val.submatrix id ι * (U.val * y).submatrix ι id ∧
      (U⁻¹)⁻¹.val.submatrix ι id * y = (U.val * y).submatrix ι id
  refine ⟨inv_mem hU, fun i j hij ↦ hz j (hm j) (ι i) (fun b _ hb ↦ by simpa [← ι.injective hb] using hij), ?_, ?_⟩
  · have hrows (i : n) (hi : i ∉ Set.range ι) (j : k) : (U.val * y) i j = 0 :=
      hz j (hm j) i (fun b _ h ↦ (hi ⟨b, h.symm⟩).elim)
    calc y = U⁻¹.val * (U.val * y) := by simp [← Matrix.mul_assoc]
      _ = U⁻¹.val.submatrix id ι * (U.val * y).submatrix ι id := ext fun i j ↦
        (Fintype.sum_of_injective ι ι.injective _ _ (by simp +contextual [hrows]) fun _ ↦ rfl).symm
  · rw [inv_inv, submatrix_mul _ _ ι id id Function.bijective_id, submatrix_id_id]

/-- Hermite factors for `Fin` indices, with increasing indices breaking weight ties.
Rewritten from `New.IsValuationPair.hermite`. -/
def hermiteFin {m p : ℕ} (split : ValuationPairOps R) (ι : Fin p ↪ Fin m)
    (y : Matrix (Fin m) (Fin p) A) (wt : Fin p → ℕ := 0) :=
  split.hermiteOfOrder (List.finRange m) (List.finRange p) ι y wt

/-- The computed finite Hermite factors give the original existence statement.
Rewritten from `New.IsValuationPair.hermite`. -/
lemma exists_hermiteFin {m p : ℕ} (split : ValuationPairOps R) (ι : Fin p ↪ Fin m)
    (y : Matrix (Fin m) (Fin p) A) (wt : Fin p → ℕ := 0) :
    ∃ᵉ (U ∈ intGL (Fin m) R) (D : Matrix (Fin p) (Fin p) A),
      D.BlockTriangular wt ∧ y = U.val.submatrix id ι * D ∧ U⁻¹.val.submatrix ι id * y = D := by
  let h := split.hermiteFin ι y wt
  have hs := split.hermiteOfOrder_spec (List.finRange m) (List.finRange p)
    (by simp) (by simp) (List.nodup_finRange p) ι y wt
  exact ⟨h.1, hs.1, h.2, hs.2⟩

/-- Append a zero block to use Hermite reduction for primitive columns.
Rewritten from `New.IsValuationPair.exists_isPrimitiveMatrix_mul`. -/
def primitiveFactors (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (X : Matrix n k A) (wt : k → ℕ) : GL (n ⊕ k) A × Matrix k k A :=
  split.hermiteOfOrder (rows.map Sum.inl ++ cols.map Sum.inr) cols .inr (X.fromRows 0) wt

/-- The blocks of the padded Hermite factors recover the input and square factor.
Rewritten from `New.IsValuationPair.exists_isPrimitiveMatrix_mul`. -/
lemma primitiveFactors_spec (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup)
    (X : Matrix n k A) (wt : k → ℕ) :
    let h := split.primitiveFactors rows cols X wt
    h.1 ∈ intGL (n ⊕ k) R ∧ h.2.BlockTriangular wt ∧ X = h.1.val.toBlocks₁₂ * h.2 ∧
      h.1⁻¹.val.toBlocks₂₁ * X = h.2 := by
  have hcov : ∀ i : n ⊕ k, i ∈ rows.map Sum.inl ++ cols.map Sum.inr := by
    rintro (i | i) <;> simp [hr, hc]
  obtain ⟨hU, ht, hprod, hinv⟩ :=
    split.hermiteOfOrder_spec _ cols hcov hc hn (.inr : k ↪ n ⊕ k) (X.fromRows 0) wt
  refine ⟨hU, ht, ext fun i j ↦ ?_, ext fun i j ↦ ?_⟩
  · simpa [primitiveFactors, toBlocks₁₂, mul_apply] using congrFun₂ hprod (.inl i) j
  · simpa [primitiveFactors, toBlocks₂₁, mul_apply] using congrFun₂ hinv i j

/-- Compute the triangular multiplier using the supplied left inverse. The inverse of the
multiplier is the square factor of the padded Hermite reduction.
Rewritten from `New.IsValuationPair.exists_isPrimitiveMatrix_mul`. -/
def primitiveMultiplier (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup)
    (X : Matrix n k A) (L : Matrix k n A) (hL : L * X = 1) (wt : k → ℕ := 0) : GL k A :=
  let h := split.primitiveFactors rows cols X wt
  let b := L * h.1.val.toBlocks₁₂
  have hb : b * h.2 = 1 := by
    rw [Matrix.mul_assoc, ← (split.primitiveFactors_spec rows cols hr hc hn X wt).2.2.1, hL]
  ⟨b, h.2, hb, mul_eq_one_comm.1 hb⟩

/-- The computed multiplier and the left inverse from its padded Hermite reduction.
Rewritten from `New.IsValuationPair.exists_isPrimitiveMatrix_mul`. -/
def primitiveLeftInverse (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (X : Matrix n k A) (wt : k → ℕ := 0) : Matrix k n A :=
  (split.primitiveFactors rows cols X wt).1⁻¹.val.toBlocks₂₁

/-- Both the normalized input and its computed left inverse are integral.
Rewritten from `New.IsValuationPair.exists_isPrimitiveMatrix_mul`. -/
lemma primitiveMultiplier_leftInverse_spec (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup)
    (X : Matrix n k A) (L : Matrix k n A) (hL : L * X = 1) (wt : k → ℕ := 0) :
    let b := split.primitiveMultiplier rows cols hr hc hn X L hL wt
    let J := split.primitiveLeftInverse rows cols X wt
    b.val.BlockTriangular wt ∧ IsIntMatrix R (X * b.val) ∧
      IsIntMatrix R J ∧ J * (X * b.val) = 1 := by
  let h := split.primitiveFactors rows cols X wt
  let b := split.primitiveMultiplier rows cols hr hc hn X L hL wt
  obtain ⟨hU, ht, hprod, hinv⟩ := split.primitiveFactors_spec rows cols hr hc hn X wt
  obtain ⟨hU_val, hU_inv⟩ := mem_intGL.1 hU
  have hD : b⁻¹.val = h.2 := rfl
  have hb : X * b.val = h.1.val.toBlocks₁₂ := by
    calc
      X * b.val = (h.1.val.toBlocks₁₂ * b⁻¹.val) * b.val := by rw [hD, ← hprod]
      _ = _ := by simp [Matrix.mul_assoc]
  have htri : b.val.BlockTriangular wt := by
    simpa only [← Matrix.coe_units_inv, inv_inv] using
      (blockTriangular_inv_of_blockTriangular (show b⁻¹.val.BlockTriangular wt from ht))
  refine ⟨htri, by rw [hb]; exact fun i j ↦ hU_val (.inl i) (.inr j),
    fun i j ↦ hU_inv (.inr i) (.inl j), ?_⟩
  change h.1⁻¹.val.toBlocks₂₁ * (X * b.val) = 1
  rw [← Matrix.mul_assoc, hinv, ← hD, Units.inv_mul]

/-- The computed multiplier is block triangular and makes the input primitive.
Rewritten from `New.IsValuationPair.exists_isPrimitiveMatrix_mul`. -/
lemma primitiveMultiplier_spec (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup)
    (X : Matrix n k A) (L : Matrix k n A) (hL : L * X = 1) (wt : k → ℕ := 0) :
    let b := split.primitiveMultiplier rows cols hr hc hn X L hL wt
    b.val.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.val) := by
  obtain ⟨ht, hX, hJ, hJX⟩ := split.primitiveMultiplier_leftInverse_spec rows cols hr hc hn X L hL wt
  exact ⟨ht, hX, split.primitiveLeftInverse rows cols X wt, hJ, hJX⟩

/-- A right multiplier clearing columns outside the embedding, computed by transposition.
Rewritten from `New.IsValuationPair.exists_mul_clear_cols`. -/
def clearColsOfOrder (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (M : Matrix k n A) (ι : k ↪ n) : GL n A :=
  transposeGL (split.hermiteOfOrder rows cols ι Mᵀ 0).1⁻¹

/-- The right multiplier is integral and clears the prescribed columns.
Rewritten from `New.IsValuationPair.exists_mul_clear_cols`. -/
lemma clearColsOfOrder_spec (split : ValuationPairOps R) (rows : List n) (cols : List k)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup)
    (M : Matrix k n A) (ι : k ↪ n) :
    let V := split.clearColsOfOrder rows cols M ι
    V ∈ intGL n R ∧ ∀ a j, j ∉ Set.range ι → (M * V.val) a j = 0 := by
  let h := split.hermiteOfOrder rows cols ι Mᵀ 0
  obtain ⟨hU, -, hprod, -⟩ := split.hermiteOfOrder_spec rows cols hr hc hn ι Mᵀ 0
  change transposeGL h.1⁻¹ ∈ intGL n R ∧ _
  have h_rows : h.1⁻¹.val * Mᵀ = (1 : Matrix n n A).submatrix id ι * h.2 := by
    rw [hprod, ← Matrix.mul_assoc, ← h.1.inv_mul, submatrix_mul _ _ id id ι Function.bijective_id,
      submatrix_id_id]
  refine ⟨(transposeGL_mem_intGL_iff _).2 (inv_mem hU), fun a j hj ↦ ?_⟩
  have he : ((1 : Matrix n n A).submatrix id ι * h.2) j a = 0 := by
    simp [mul_apply, one_apply, fun i ↦ show j ≠ ι i from fun h ↦ hj ⟨i, h.symm⟩]
  simpa [clearColsOfOrder, h, transposeGL, mul_apply, mul_comm] using
    (congrFun₂ h_rows j a).trans he

/-- An exhaustive order is available for proofs that only need an existential conclusion. -/
lemma exists_fullOrder (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ l : List ι, l.Nodup ∧ ∀ i, i ∈ l := by
  obtain ⟨l, hn, he⟩ := exists_finsetOrder (Finset.univ : Finset ι)
  exact ⟨l, hn, fun i ↦ List.mem_toFinset.1 (he.symm ▸ Finset.mem_univ i)⟩

omit [DecidableEq k] in
/-- The Hermite computation implies the original existence statement at any finite indices.
Rewritten from `New.IsValuationPair.hermite`. -/
lemma exists_hermite (split : ValuationPairOps R) (ι : k ↪ n) (y : Matrix n k A)
    (wt : k → ℕ := 0) :
    ∃ᵉ (U ∈ intGL n R) (D : Matrix k k A),
      D.BlockTriangular wt ∧ y = U.val.submatrix id ι * D ∧ U⁻¹.val.submatrix ι id * y = D := by
  classical
  obtain ⟨rows, -, hr⟩ := exists_fullOrder n
  obtain ⟨cols, hn, hc⟩ := exists_fullOrder k
  let h := split.hermiteOfOrder rows cols ι y wt
  have hs := split.hermiteOfOrder_spec rows cols hr hc hn ι y wt
  exact ⟨h.1, hs.1, h.2, hs.2⟩

/-- The primitive computation recovers the original conclusion from existence of a left inverse.
Rewritten from `New.IsValuationPair.exists_isPrimitiveMatrix_mul`. -/
lemma exists_primitiveMultiplier (split : ValuationPairOps R) {X : Matrix n k A}
    (hX : HasLeftInv X) (wt : k → ℕ := 0) :
    ∃ b : GL k A, b.val.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.val) := by
  obtain ⟨rows, -, hr⟩ := exists_fullOrder n
  obtain ⟨cols, hn, hc⟩ := exists_fullOrder k
  obtain ⟨L, hL⟩ := hX
  exact ⟨split.primitiveMultiplier rows cols hr hc hn X L hL wt,
    split.primitiveMultiplier_spec rows cols hr hc hn X L hL wt⟩

omit [DecidableEq k] in
/-- Column clearing recovers the original existence statement for all finite indices.
Rewritten from `New.IsValuationPair.exists_mul_clear_cols`. -/
lemma exists_clearCols (split : ValuationPairOps R) (M : Matrix k n A) (ι : k ↪ n) :
    ∃ V ∈ intGL n R, ∀ᵉ (a : k) (j ∉ Set.range ι), (M * V.val) a j = 0 := by
  classical
  obtain ⟨rows, -, hr⟩ := exists_fullOrder n
  obtain ⟨cols, hn, hc⟩ := exists_fullOrder k
  exact ⟨split.clearColsOfOrder rows cols M ι, split.clearColsOfOrder_spec rows cols hr hc hn M ι⟩

end New.ValuationPairOps
