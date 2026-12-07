module

public import KeyTheorems.Exchange.MatchedFunctions.MatchingPartners

/-!
# Invertible completions of matrix blocks

The rows of inverse matrices define a finite fibre of completions. A determinant character
weights the average of a function of the first columns. The transition on first columns makes
the weighted values agree across a fibre. The remaining results concern left inverses of
matrix blocks and the effect of invertible changes of coordinates on matched functions.

## Relation to the literature

Source: undetermined. General facts on invertible completions of matrix blocks over a finite ring;
no reference is recorded here.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

section InvertibleCompletions

open Matrix Finset Fintype Equiv Function MulChar

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

variable {R : Type} [Fintype R]
  {a b N n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype N]
  [DecidableEq N] [Fintype n] [DecidableEq n]

variable [CommRing R]

/-! ### The matched function of a function, and blocks of invertible matrices -/

/-- The embedding `g ↦ g ⊕ 1` of `GL b R` in `GL n R`, in the order of the basis given by `e`.
The abbreviation lets the determinant and the block action reduce to those of `blockGL`. -/
abbrev blockInlGL (e : b ⊕ a ≃ n) : GL b R →* GL n R :=
  (reindexGL e).toMonoidHom.comp (blockGL (R := R).comp (MonoidHom.inl (GL b R) (GL a R)))

omit [Fintype R] in
lemma blockInlGL_sumEmpty (g : GL b R) : blockInlGL (sumEmpty b Empty) g = g := by
  simp [Units.ext_iff, ← ext_iff]

open scoped Classical in
/-- The invertible completions whose last inverse rows are the given matrix. -/
def lastRowsFibre (e : b ⊕ a ≃ n) (x : Matrix a n R) : Finset (GL n R) :=
  Finset.univ.filter (fun γ ↦ invLastRows e γ = x)

/-- Average the weighted values of `Ψ` over the invertible completions of the given rows.
The empty fibre gives zero. Under the matching conditions all summands agree. -/
def matchOf (χ : MulChar R ℂ) (e : b ⊕ a ≃ n) (Ψ : Matrix n b R → ℂ)
    (x : Matrix a n R) : ℂ :=
  (∑ γ ∈ lastRowsFibre e x, χ γ.val.det * Ψ (firstCols e γ)) / (lastRowsFibre e x).card

variable {χ : MulChar R ℂ} {e : b ⊕ a ≃ n} {Φ Φ' : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ}

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- Membership in the fibre is the defining equality of inverse rows. -/
@[simp]
lemma mem_lastRowsFibre {x : Matrix a n R} {γ : GL n R} :
    γ ∈ lastRowsFibre e x ↔ invLastRows e γ = x := by
  classical
  simp [lastRowsFibre]

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- A nonzero value of the average has a nonempty fibre. -/
lemma lastRowsFibre_nonempty_of_matchOf_ne_zero {x : Matrix a n R}
    (hx : matchOf χ e Ψ x ≠ 0) : (lastRowsFibre e x).Nonempty := by
  by_contra h_empty
  exact hx (by simp [matchOf, Finset.not_nonempty_iff_eq_empty.1 h_empty])

omit [Fintype R] [DecidableEq a] [DecidableEq b] [Fintype a] in
/-- Equal last inverse rows let one recover the first columns of `γ'` using the first inverse
rows of `γ`. -/
lemma firstCols_mul_transitionMatrix [Finite a] {γ γ' : GL n R}
    (h_eq : invLastRows e γ = invLastRows e γ') :
    firstCols e γ * (invFirstRows e γ * firstCols e γ') = firstCols e γ' :=
  firstCols_mul_invFirstRows_mul e γ (by rw [h_eq, invLastRows_mul_firstCols])

omit [Fintype R] in
/-- If the rows `a` of `γ⁻¹` and `γ'⁻¹` agree, then the columns `b` of `γ'` are those of `γ`
multiplied on the right by an invertible `h` with `det γ' = det γ * det h`. -/
noncomputable def firstColumnTransition {γ γ' : GL n R}
    (h_eq : invLastRows e γ = invLastRows e γ') : GL b R :=
  have h_cols := firstCols_mul_transitionMatrix h_eq
  have h_cols' := firstCols_mul_transitionMatrix h_eq.symm
  { val := invFirstRows e γ * firstCols e γ'
    inv := invFirstRows e γ' * firstCols e γ
    val_inv := by rw [Matrix.mul_assoc, h_cols', invFirstRows_mul_firstCols]
    inv_val := by rw [Matrix.mul_assoc, h_cols, invFirstRows_mul_firstCols] }

omit [Fintype R] [DecidableEq a] in
/-- The matrix of the transition is the first inverse rows of `γ` times the first columns of
`γ'`. -/
lemma firstColumnTransition_val {γ γ' : GL n R}
    (h_eq : invLastRows e γ = invLastRows e γ') :
    (firstColumnTransition h_eq).val = invFirstRows e γ * firstCols e γ' :=
  rfl

omit [Fintype R] [DecidableEq a] in
/-- The transition changes the first columns and multiplies the determinant by its own
determinant. -/
lemma firstColumnTransition_spec {γ γ' : GL n R}
    (h_eq : invLastRows e γ = invLastRows e γ') :
    firstCols e γ' = firstCols e γ * (firstColumnTransition h_eq).val ∧
      γ'.val.det = γ.val.det * (firstColumnTransition h_eq).val.det := by
  rw [firstColumnTransition_val h_eq]
  refine ⟨(firstCols_mul_transitionMatrix h_eq).symm, ?_⟩
  let d : R := ((fromRows (invFirstRows e γ) (invLastRows e γ)).submatrix e.symm id).det
  have h_one : d * γ.val.det = 1 := by
    rw [det_fromRows_invLastRows, invFirstRows_mul_firstCols, det_one]
  have h_mixed : d * γ'.val.det = (invFirstRows e γ * firstCols e γ').det := by
    simp only [d, h_eq, det_fromRows_invLastRows]
  linear_combination γ.val.det * h_mixed - γ'.val.det * h_one

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- In a nonempty fibre, the average of a constant weighted value is that value. -/
private lemma matchOf_eq_of_const_on_fibre {x : Matrix a n R} {c : ℂ}
    (h_fibre : (lastRowsFibre e x).Nonempty)
    (h_term : ∀ γ ∈ lastRowsFibre e x, χ γ.val.det * Ψ (firstCols e γ) = c) :
    matchOf χ e Ψ x = c := by
  have h_card : ((lastRowsFibre e x).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 h_fibre).ne'
  rw [matchOf, Finset.sum_congr rfl h_term, Finset.sum_const, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ h_card]

omit [DecidableEq a] in
/-- The finite average gives a function matched to `Ψ` when `Ψ` has the support and
character conditions. The character condition makes the weighted terms constant on each fibre.
The matching function is obtained by a finite average. -/
lemma areMatched_matchOf
    (h_supp : ∀ y : Matrix n b R, Ψ y ≠ 0 → ∃ γ : GL n R, y = firstCols e γ)
    (h_right_mul : ∀ (y : Matrix n b R) (h : GL b R), χ h.val.det * Ψ (y * h.val) = Ψ y) :
    AreMatched ⊤ e χ (matchOf χ e Ψ) Ψ := by
  classical
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun γ _ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := lastRowsFibre_nonempty_of_matchOf_ne_zero hx
    exact ⟨γ, by simp [mem_intGL], (mem_lastRowsFibre.1 hγ).symm⟩
  · simpa [mem_intGL] using h_supp y hy
  · refine matchOf_eq_of_const_on_fibre ⟨γ, mem_lastRowsFibre.2 rfl⟩ fun γ' hγ' ↦ ?_
    have h_eq : invLastRows e γ = invLastRows e γ' := (mem_lastRowsFibre.1 hγ').symm
    obtain ⟨h_cols, h_det⟩ := firstColumnTransition_spec h_eq
    rw [h_cols, h_det, map_mul, mul_assoc, h_right_mul]

omit [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype R] [Fintype a] in
/-- If `Φ` and `Φ'` are both matched with `Ψ` (`AreMatched ⊤ e χ`), then `Φ = Φ'`. Both vanish off
the matrices `invLastRows e γ` (the rows `a` of `γ⁻¹`), for invertible `γ`. There both take the
value `χ (det γ) * Ψ (firstCols e γ)`. -/
lemma _root_.Exchange.AreMatched.unique
    (hΦ : AreMatched ⊤ e χ Φ Ψ) (hΦ' : AreMatched ⊤ e χ Φ' Ψ) :
    Φ = Φ' := by
  classical
  funext x
  by_cases hx : ∃ γ ∈ intGL n ⊤, x = invLastRows e γ
  · obtain ⟨γ, hγ, rfl⟩ := hx
    rw [hΦ.apply_eq γ hγ, hΦ'.apply_eq γ hγ]
  · rw [of_not_not (mt (hΦ.supp_left x) hx), of_not_not (mt (hΦ'.supp_left x) hx)]

omit [Fintype R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- Let `e : b ⊕ a ≃ n` split the index set `n` into `b` and `a`, let `Φ` be a function on `a × n`
matrices and `Ψ` one on `n × b` matrices over `R`, and let `g` be invertible. Suppose that they are
matched over all of `R` (the `⊤`): they vanish off the rows `a` of `γ⁻¹`, resp. the columns `b` of
`γ`, for invertible `γ`, and there `Φ` is `χ (det γ)` times `Ψ`. Then `x ↦ c χ (det g) Φ (x g)` and
`y ↦ c Ψ (g⁻¹ y)` are matched functions. -/
lemma _root_.Exchange.AreMatched.translate
    (h_matched : AreMatched (⊤ : Subring R) e χ Φ Ψ) (c : ℂ) (g : GL n R) :
    AreMatched (⊤ : Subring R) e χ (fun x : Matrix a n R ↦ c * χ g.val.det * Φ (x * g.val))
      fun y : Matrix n b R ↦ c * Ψ (g⁻¹.val * y) := by
  have h_rows (k γ : GL n R) : invLastRows e γ * k.val = invLastRows e (k⁻¹ * γ) := by
    simp [← ext_iff, Matrix.mul_apply]
  have h_cols (k γ : GL n R) : k.val * firstCols e γ = firstCols e (k * γ) := by
    simp [← ext_iff, Matrix.mul_apply]
  have h_mem_top (γ : GL n R) : γ ∈ intGL n (⊤ : Subring R) := by simp [mem_intGL]
  refine ⟨fun x h_ne ↦ ?_, fun y h_ne ↦ ?_, fun γ _ ↦ ?_⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_left (x * g.val) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simpa [← hγ] using h_rows g⁻¹ γ⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_right (g⁻¹.val * y) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simp [← h_cols, ← hγ]⟩
  · have h_det : γ.val.det = g.val.det * (g⁻¹ * γ).val.det := by simp [← det_mul]
    rw [h_rows, h_cols, h_matched.apply_eq _ (h_mem_top _), h_det, map_mul]
    ring

omit [Fintype R] [Fintype b] [DecidableEq n] [DecidableEq N] in
/-- Extending a left inverse of the first row block by zero gives a left inverse of the matrix. -/
private lemma fromCols_zero_mul_eq_one {X : Matrix (N ⊕ n) b R} {L : Matrix b N R}
    (hL : L * X.toRows₁ = 1) :
    fromCols L (0 : Matrix b n R) * X = 1 := by
  calc
    _ = fromCols L (0 : Matrix b n R) * fromRows X.toRows₁ X.toRows₂ :=
      congrArg (fromCols L (0 : Matrix b n R) * ·) X.fromRows_toRows.symm
    _ = 1 := by rw [fromCols_mul_fromRows, Matrix.zero_mul, add_zero, hL]

omit [Fintype R] [Fintype b] [DecidableEq n] [DecidableEq N] in
/-- Extending a left inverse of the second row block by zero gives a left inverse of the matrix. -/
private lemma fromCols_zero_right_mul_eq_one {X : Matrix (N ⊕ n) b R} {L : Matrix b n R}
    (hL : L * X.toRows₂ = 1) :
    fromCols (0 : Matrix b N R) L * X = 1 := by
  calc
    _ = fromCols (0 : Matrix b N R) L * fromRows X.toRows₁ X.toRows₂ :=
      congrArg (fromCols (0 : Matrix b N R) L * ·) X.fromRows_toRows.symm
    _ = 1 := by rw [fromCols_mul_fromRows, Matrix.zero_mul, zero_add, hL]

omit [Fintype N] [DecidableEq a] [Fintype R] [Fintype b] in
/-- Let `k` be invertible. If `firstCols e k` has a left inverse `s` whose columns indexed by an
injection `f` vanish, then the columns indexed by `f` of `invLastRows e k` form a matrix with a left
inverse. -/
lemma hasLeftInv_submatrix_invLastRows [Finite b] (k : GL n R) {s : Matrix b n R}
    (hs : s * firstCols e k = 1) {f : N → n} (hf : Injective f) (h_zero : s.submatrix id f = 0) :
    HasLeftInv ((invLastRows e k).submatrix id f) := by
  let : Fintype b := Fintype.ofFinite b
  -- The square matrix `P` with rows `s`, `invLastRows e k` has determinant inverse to `det k`. In
  -- `P⁻¹ P = 1`, read at the columns `f`, the rows `s` of `P` contribute nothing.
  let P : Matrix n n R := (fromRows s (invLastRows e k)).submatrix e.symm id
  have h_det : P.det * k.val.det = 1 := by rw [det_fromRows_invLastRows, hs, det_one]
  have h_inv : P⁻¹ * P = 1 := nonsing_inv_mul P (.of_mul_eq_one k.val.det h_det)
  have h_entry (t : b) (j : N) : s t (f j) = 0 := ext_iff.2 h_zero t j
  refine ⟨P⁻¹.submatrix f (e ∘ .inr), Matrix.ext fun i j ↦ ?_⟩
  simpa [P, Matrix.mul_apply, ← e.sum_comp, h_entry, Matrix.one_apply, hf.eq_iff]
    using ext_iff.2 h_inv (f i) (f j)

omit [DecidableEq a] [Fintype R] [Fintype b] in
/-- Let `e` split the index set `N ⊕ n` into `b` and `a` and let `k` be invertible. Consider the
columns `b` of `k` (`firstCols e k`) and the rows `a` of `k⁻¹` (`invLastRows e k`). If the rows `N`
of the former have a left inverse, so have the columns `n` of the latter, and likewise with `N` and
`n` exchanged. -/
lemma hasLeftInv_toCols_of_hasLeftInv_toRows [Finite b] (e : b ⊕ a ≃ N ⊕ n) (k : GL (N ⊕ n) R) :
    (HasLeftInv (firstCols e k).toRows₁ → HasLeftInv (invLastRows e k).toCols₂) ∧
    (HasLeftInv (firstCols e k).toRows₂ → HasLeftInv (invLastRows e k).toCols₁) := by
  -- Extend the given left inverse `L` by zero to a left inverse `s` of `firstCols e k`. Stacking
  -- `s` on `invLastRows e k` gives an invertible matrix with a zero block in the rows `s`, so the
  -- columns of `invLastRows e k` under this block have a left inverse
  -- (`hasLeftInv_submatrix_invLastRows`).
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · have h_ext : fromCols L (0 : Matrix b n R) * firstCols e k = 1 := by
      exact fromCols_zero_mul_eq_one hL
    have h_zero : (fromCols L (0 : Matrix b n R)).submatrix id Sum.inr = 0 := toCols₂_fromCols L 0
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inr_injective h_zero
  · have h_ext : fromCols (0 : Matrix b N R) L * firstCols e k = 1 := by
      exact fromCols_zero_right_mul_eq_one hL
    have h_zero : (fromCols (0 : Matrix b N R) L).submatrix id Sum.inl = 0 := toCols₁_fromCols 0 L
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inl_injective h_zero

omit [Fintype R] [DecidableEq a] [Fintype a] [Fintype b] in
/-- Let any two elements `r`, `s` of `R` be multiples of `(1 - ε) r + ε s` for some idempotent `ε`
(the hypothesis `hR`), and let `e` split the index set `N ⊕ n` into `b` and `a`. If the rows `N` or
the rows `n` of an `(N ⊕ n) × b` matrix `y` have a left inverse, then `y` is the block
`firstCols e γ` of the columns `b` of an invertible matrix `γ`. -/
lemma exists_eq_firstCols [Finite a] [Finite b] (hR : IsValuationPair (⊤ : Subring R)) (e : b ⊕ a ≃ N ⊕ n)
    {y : Matrix (N ⊕ n) b R} (h_leftInv : HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂)
    (ops : Option (ValuationPairOps (⊤ : Subring R)) := none) :
    ∃ γ : GL (N ⊕ n) R, y = firstCols e γ := by
  obtain ⟨M, hM⟩ : HasLeftInv y := by
    obtain ⟨M, hM⟩ | ⟨M, hM⟩ := h_leftInv
    · exact ⟨fromCols M 0, fromCols_zero_mul_eq_one hM⟩
    · exact ⟨fromCols 0 M, fromCols_zero_right_mul_eq_one hM⟩
  have h_prim : IsPrimitiveMatrix ⊤ y := ⟨fun _ _ ↦ trivial, M, fun _ _ ↦ trivial, hM⟩
  cases ops with
  | none => simpa [mem_intGL] using (hR.exists_firstCols_iff e).2 h_prim
  | some split => simpa [mem_intGL] using (split.exists_firstCols_iff e).2 h_prim

end Exchange

end InvertibleCompletions

end
