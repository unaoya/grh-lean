module

public import Lib.General.LinearAlgebra.PairSplit
public import Lib.General.LinearAlgebra.HermiteForm

/-! # Elementary row operations and an ordered column sweep -/

@[expose] public section

namespace New.ValuationPairOps

open Matrix

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- The two transvections that place the paired generator in row `i₀` and clear row `i`.
Rewritten from `New.IsValuationPair.exists_row_op`. -/
def rowOp (split : ValuationPairOps R) {i₀ i : n} (hne : i₀ ≠ i) (y : Matrix n k A)
    (a : k) : GL n A :=
  let s := split (y i₀ a) (y i a)
  transvectionGL hne.symm (-(s.z : A)) * transvectionGL hne ((s.e : A) - s.e * s.x)

/-- The row operation is integral, clears the specified entry, and preserves other rows and
columns where the two affected rows were zero.
Rewritten from `New.IsValuationPair.exists_row_op`. -/
lemma rowOp_spec (split : ValuationPairOps R) {i₀ i : n} (hne : i₀ ≠ i) (y : Matrix n k A)
    (a : k) :
    let W := split.rowOp hne y a
    W ∈ intGL n R ∧ (W.val * y) i a = 0 ∧
      (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
      ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j := by
  let s := split (y i₀ a) (y i a)
  let e : A := s.e
  let x : A := s.x
  let z : A := s.z
  have e_idem : e * e = e := congrArg Subtype.val s.idem
  have he : e ∈ R := s.e.property
  have hx : x ∈ R := s.x.property
  have hz : z ∈ R := s.z.property
  have y₀_eq : y i₀ a = (y i₀ a - e * (y i₀ a - y i a)) * x := s.left_eq
  have y_eq : y i a = (y i₀ a - e * (y i₀ a - y i a)) * z := s.right_eq
  let W : GL n A := transvectionGL hne.symm (-z) * transvectionGL hne (e - e * x)
  change W ∈ intGL n R ∧ (W.val * y) i a = 0 ∧
    (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
    ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j
  have g_eq : y i₀ a + (e - e * x) * y i a = y i₀ a - e * (y i₀ a - y i a) := by
    linear_combination e * y₀_eq - x * (y i₀ a - y i a) * e_idem
  have row_i₀ (j : k) : (W.val * y) i₀ j = y i₀ j + (e - e * x) * y i j := by
    simp [W, Matrix.mul_assoc, hne]
  have row_i (j : k) : (W.val * y) i j = y i j - z * (y i₀ j + (e - e * x) * y i j) := by
    simp [W, Matrix.mul_assoc, hne.symm, sub_eq_add_neg]
  have other_rows (r : n) (j : k) (hr₀ : r ≠ i₀) (hr : r ≠ i) : (W.val * y) r j = y r j := by
    simp [W, Matrix.mul_assoc, hr₀, hr]
  refine ⟨mul_mem (transvectionGL_mem_intGL _ (neg_mem hz))
    (transvectionGL_mem_intGL _ (sub_mem he (mul_mem he hx))), ?_, other_rows, fun r j _ _ ↦ ?_⟩
  · linear_combination row_i a + y_eq - z * g_eq
  · -- `r` is `i`, `i₀` or neither: each new entry is then the old one
    grind [eq_or_ne r i, eq_or_ne r i₀]


/-- Clear the rows in the supplied order, skipping the pivot row.
Rewritten from `New.IsValuationPair.exists_clear_col`. -/
def clearCol (split : ValuationPairOps R) (y : Matrix n k A) (a : k) (i₀ : n)
    (rows : List n) : GL n A :=
  rows.foldl (fun W i ↦ if h : i₀ ≠ i then split.rowOp h (W.val * y) a * W else W) 1

/-- A column sweep clears every listed row and keeps columns vanishing on the pivot row and
the listed rows.
Rewritten from `New.IsValuationPair.exists_clear_col`. -/
lemma clearCol_spec (split : ValuationPairOps R) (y : Matrix n k A) (a : k) {i₀ : n}
    (rows : List n) (hp : i₀ ∉ rows) :
    let W := split.clearCol y a i₀ rows
    W ∈ intGL n R ∧ (∀ i ∈ rows, (W.val * y) i a = 0) ∧
      ∀ j : k, y i₀ j = 0 → (∀ i ∈ rows, y i j = 0) → ∀ r : n, (W.val * y) r j = y r j := by
  induction rows using List.reverseRecOn with
  | nil => simp [clearCol]
  | append_singleton rows i ih =>
    have hp' : i₀ ∉ rows := fun h ↦ hp (List.mem_append_left _ h)
    have hne : i₀ ≠ i := fun h ↦ hp (List.mem_append_right _ (by simp [h]))
    obtain ⟨hW, W_zero, W_keep⟩ := ih hp'
    let W := split.clearCol y a i₀ rows
    let V := split.rowOp hne (W.val * y) a
    obtain ⟨hV, V_zero, V_other, V_keep⟩ := split.rowOp_spec hne (W.val * y) a
    have heq : split.clearCol y a i₀ (rows ++ [i]) = V * W := by
      simp [clearCol, List.foldl_append, hne, V, W]
    dsimp only
    rw [heq]
    refine ⟨mul_mem hV hW, fun r hr ↦ ?_, fun j hj₀ hjt r ↦ ?_⟩ <;>
      rw [Units.val_mul, Matrix.mul_assoc]
    · by_cases hri : r = i
      · simpa [hri] using V_zero
      · have hrt : r ∈ rows := by simpa [hri] using hr
        rw [V_other r a (ne_of_mem_of_not_mem hrt hp') hri, W_zero r hrt]
    · have hcol := W_keep j hj₀ (fun t ht ↦ hjt t (List.mem_append_left _ ht))
      rw [V_keep r j ((hcol i₀).trans hj₀)
        ((hcol i).trans (hjt i (List.mem_append_right _ (by simp)))), hcol]

/-- A finset admits a list of its elements without repetition. This is used in the
compatibility theorems, where the order itself is not part of the conclusion. -/
lemma exists_finsetOrder {ι : Type*} [DecidableEq ι] (t : Finset ι) :
    ∃ l : List ι, l.Nodup ∧ l.toFinset = t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert i t hi ih =>
    obtain ⟨l, hn, ht⟩ := ih
    exact ⟨i :: l, by simpa [← List.mem_toFinset, ht] using And.intro hi hn, by simp [ht]⟩

/-- The computed row operation supplies the original existence conclusion.
Rewritten from `New.IsValuationPair.exists_row_op`. -/
lemma exists_rowOp (split : ValuationPairOps R) {i₀ i : n} (hne : i₀ ≠ i) (y : Matrix n k A)
    (a : k) :
    ∃ W ∈ intGL n R, (W.val * y) i a = 0 ∧
      (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
      ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j :=
  ⟨split.rowOp hne y a, split.rowOp_spec hne y a⟩

/-- The ordered sweep supplies the original conclusion for any finite set of rows.
Rewritten from `New.IsValuationPair.exists_clear_col`. -/
lemma exists_clearCol (split : ValuationPairOps R) (y : Matrix n k A) (a : k)
    {i₀ : n} {t : Finset n} (hp : i₀ ∉ t) :
    ∃ W ∈ intGL n R, (∀ i ∈ t, (W.val * y) i a = 0) ∧
      ∀ j : k, y i₀ j = 0 → (∀ i ∈ t, y i j = 0) → ∀ r : n, (W.val * y) r j = y r j := by
  obtain ⟨l, -, ht⟩ := exists_finsetOrder t
  have hl : i₀ ∉ l := by simpa [← List.mem_toFinset, ht] using hp
  exact ⟨split.clearCol y a i₀ l, by
    simpa only [← ht, List.mem_toFinset] using split.clearCol_spec y a l hl⟩

end New.ValuationPairOps
