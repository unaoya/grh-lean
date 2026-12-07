module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurTableauBasis
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Foundations.PowerSeries.General.Algebra.SymmetricPowerMatrices

/-!
# Determinant twists and evaluation of Schur representations

The determinant twist gives the representation for a dominant weight. Evaluation on
tableau weights identifies its highest-weight coefficients and the one-row model.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section

/-! ## Schur representations twisted by determinants -/

/-- The action on the Weyl module of a dominant weight μ, given as (κ, e): κ_τ(h) = μ_h − μ_{h+1} is
the number of columns of height h < |n_τ| at the place τ, and the integer e_τ is the last entry of
μ_τ. The monoid homomorphism sends a family g of invertible matrices g_τ ∈ GL(n_τ, R) to ∏_τ
det(g_τ)^{e_τ} times the Schur matrix S_κ(g). -/
noncomputable def SchurModule.weylRep {Φ R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
    {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] (κ : Φ → ℕ → ℕ)
    (e : Φ → ℤ) :
    ((τ : Φ) → GL (n τ) R) →* Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R :=
  MonoidHom.mk
    { toFun := fun g : ∀ τ : Φ, GL (n τ) R ↦
        (∏ τ : Φ, (g τ).det ^ e τ) • schur κ fun τ : Φ ↦ (g τ : Matrix (n τ) (n τ) R)
      map_one' := by simp }
    (by simp [mul_zpow, smul_mul_smul, Finset.prod_mul_distrib])

/-!
## Weights of the basis, evaluation vectors, the highest basis vector, one-row shapes

Weights of the standard basis b_i = `SchurModule.nablaBasis` of the module ∇ = `SchurModule.nablaFamily`.

* `SchurModule.sum_tableauWeight_le`: the weight of each b_i is dominated by the partition
  λ = `MatrixAlgebra.diagramWeight`.
* `SchurModule.schur_mulVec_weylEval`: the Schur matrix of z carries the vector of values b_j(y)
  (`SchurModule.weylEval`) to the vector of values at zy, up to a power of determinants of y.
* `SchurModule.map_nablaBasis_eq_map_weylKernel_mul_weylEval`: a linear form that sees only basis vectors of
  highest weight is determined by its value on the kernel `SchurModule.weylKernel`.
-/

namespace SchurModule

variable {Φ : Type}
  {R : Type} [CommRing R] [Fintype Φ]
  {n : Φ → Type} {n' : Φ → Type _}
  {κ : Φ → ℕ → ℕ} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)]

open MvPolynomial Finset Matrix «GL» Equiv Fintype

omit [Fintype Φ] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Let i be a family of chosen standard fillings (`SchurModule.WeylIndexFamily`). At a place τ, the column
j of height h of the filling i_τ is an h-tuple of rows; its entries are distinct. -/
lemma tableau_col_injective (i : WeylIndexFamily n κ) (τ : Φ) (h : Fin (rankAt n τ))
    (j : Fin (κ τ h)) :
    Function.Injective ((i τ).val h j) := by
  -- A column with repeated entries gives a zero minor in the basis product at this place.
  intro s s' h_eq
  by_contra h_ne
  have h_minor : minor (m := n τ) ℤ ((i τ).val h j) = 0 :=
    det_zero_of_row_eq h_ne (by ext b; simp [h_eq])
  apply (linearIndependent_basisTableau ℤ).ne_zero (i τ)
  simp only [tableauPoly, Function.id_comp]
  exact prod_eq_zero (mem_univ h) (prod_eq_zero (mem_univ j) h_minor)

omit [Fintype Φ] in
/-- Let i be a family of chosen standard fillings (`SchurModule.WeylIndexFamily`) and τ a place. The number
`SchurModule.tableauWeight i τ a` of entries of i_τ equal to the row a, summed over all rows a, is the
number of boxes Σ_{h<|n_τ|} h·κ_τ(h). -/
lemma sum_tableauWeight (i : WeylIndexFamily n κ) (τ : Φ) :
    ∑ a : n τ, tableauWeight i τ a = ∑ h ∈ range (rankAt n τ), h * κ τ h := by
  simp [sum_comm, sum_range, mul_comm, tableauWeight, sum_card_fiberwise_eq_card_filter]

/-- Let i be a family of chosen standard fillings (`SchurModule.WeylIndexFamily`) and A a set of rows at the
place τ. Write λ = `MatrixAlgebra.diagramWeight`, so λ(τ,k) = Σ_{k<h<|n_τ|} κ_τ(h).
(a) The number of entries of i_τ lying in A (counted by `SchurModule.tableauWeight`) is at most
Σ_{k<|A|} λ(τ,k).
(b) If equality holds, every entry of a column of height h ≤ |A| lies in A. -/
lemma sum_tableauWeight_le (i : WeylIndexFamily n κ) (τ : Φ) (A : Finset (n τ)) :
    -- (a)
    ∑ a ∈ A, tableauWeight i τ a ≤ ∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ ∧
    -- (b)
    (∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ ≤ ∑ a ∈ A, tableauWeight i τ a →
     ∀ (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h),
       (h : ℕ) ≤ #A → (i τ).val h j s ∈ A) := by
  classical
  -- Count column by column: a column of height `h` has distinct entries, so at most `min #A h` of
  -- them lie in `A`. Summed over the columns, the two sides are the two sides of the claim.
  let count (p : Σ h : Fin (rankAt n τ), Fin (κ τ h)) : ℕ := #{s | (i τ).val p.fst p.snd s ∈ A}
  have h_col (p : Σ h : Fin (rankAt n τ), Fin (κ τ h)) : count p ≤ min #A p.fst := by
    apply le_min
    · -- the entries of the column that lie in `A` are distinct elements of `A`
      exact card_le_card_of_injOn _ (fun s hs ↦ by simpa using hs)
        (tableau_col_injective i τ p.fst p.snd).injOn
    · exact card_finset_fin_le _
  have h_left : ∑ a ∈ A, tableauWeight i τ a = ∑ p, count p := by
    simp [count, Fintype.sum_sigma, sum_comm, tableauWeight, sum_card_fiberwise_eq_card_filter]
  have h_right : ∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ =
      ∑ p : Σ h : Fin (rankAt n τ), Fin (κ τ h), min #A p.fst := by
    -- (`mem_range` is removed: with it simp applies `sum_comm` back and forth)
    simp [-mem_range, mul_comm, Fintype.sum_sigma, sum_range (n := rankAt n τ), sum_comm,
      diagramWeight, Finsupp.single_apply, ite_and]
  rw [h_left, h_right]
  refine ⟨sum_mono h_col, ?_⟩
  intro h_ge h j s h_le
  -- In the case of equality every column attains its bound, which is `h` when `h ≤ #A`.
  have h_all : ∀ p ∈ (univ : Finset (Σ h : Fin (rankAt n τ), Fin (κ τ h))),
      count p = min #A p.fst :=
    (sum_eq_sum_iff_of_le fun p _ ↦ h_col p).mp ((sum_mono h_col).antisymm h_ge)
  have h_full : count ⟨h, j⟩ = #(univ : Finset (Fin h)) := by
    simpa [h_le] using h_all ⟨h, j⟩ (mem_univ _)
  exact card_filter_eq_iff.mp h_full s (mem_univ s)

omit [Fintype Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Let z_τ be matrices of size n'_τ×n_τ, y an array over R with rows (τ, a), and f a polynomial
in an array with rows (τ, b). Then `MatrixAlgebra.rowSubst z f` evaluated at y is f evaluated at the product
array zy, whose entry at row (τ, b) and column k is Σ_a z_τ(b,a)·y((τ,a),k). -/
lemma GL.eval_rowSubst (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (y : ((τ : Φ) × n τ) × ℕ → R)
    (f : MatrixPoly ((τ : Φ) × n' τ) R) :
    eval y (rowSubst z f) = eval (fun x : ((τ : Φ) × n' τ) × ℕ ↦
      ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2)) f := by
  -- `rowSubst z` substitutes a polynomial for each variable (it is `bind₁`), and evaluation after
  -- a substitution evaluates the substituted polynomials (`eval₂Hom_bind₁`).
  rw [rowSubst, aeval_eq_bind₁, MvPolynomial.eval, eval₂Hom_bind₁]
  simp

omit [∀ τ : Φ, DecidableEq (n' τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Assume `FitsRanks n n' κ`: for every τ, |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|.
Let z_τ be matrices of size n'_τ × n_τ, let y be an array with rows (τ, a), and let zy be the array
with entries (zy)_{(τ,b),k} = Σ_a z_τ(b,a) y_{(τ,a),k}. Write ev_y for the vector of values b_j(y)
of the basis products of minors `nablaBasis` (`weylEval`) and d τ = κ_τ(|n_τ|) if |n_τ| < |n'_τ|,
else 0. Then ∏_τ det(y_τ)^{d τ} · S_κ(z) ev_y = ev_{zy}, where y_τ is the square block of the first
|n_τ| columns of y at τ and S_κ(z) = `schur κ z` is the matrix expressing each b'_i(zy) in the
b_j(y) ∏_τ det(y_τ)^{d τ}. -/
lemma schur_mulVec_weylEval [DecidableEq Φ]
    (h_fits : FitsRanks n n' κ) (z : (τ : Φ) → Matrix (n' τ) (n τ) R)
    (y : ((τ : Φ) × n τ) × ℕ → R) :
    (detPow R n (schurDetExp n n' κ)).eval y • schur κ z *ᵥ weylEval n κ y =
      weylEval n' κ fun x : ((τ : Φ) × n' τ) × ℕ ↦
        ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by
  -- Evaluate at `y` the expansion `b'_i(zy) = Σ_j S(z)_{ij} b_j(y) ∏ det(y_τ)^{d_τ}` of
  -- `sum_schur_smul_nablaBasis`, one row `i` at a time.
  funext i
  simpa [weylEval, GL.eval_rowSubst, mulVec, dotProduct, mul_sum, mul_rotate', mul_comm, mul_left_comm] using
    congrArg (eval y) (sum_schur_smul_nablaBasis h_fits z i)

omit [∀ τ : Φ, DecidableEq (n' τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Suppose the sizes fit κ (`MatrixAlgebra.FitsRanks`) and the determinant exponents `MatrixAlgebra.schurDetExp` are
all zero. Then the Schur matrix S_κ(z) carries the evaluation vector `SchurModule.weylEval` at y to the
evaluation vector at the product array zy. -/
lemma schur_mulVec_weylEval_of_schurDetExp_eq_zero [DecidableEq Φ] (h_fits : FitsRanks n n' κ)
    (h_detExp : schurDetExp n n' κ = 0) (z : (τ : Φ) → Matrix (n' τ) (n τ) R)
    (y : ((τ : Φ) × n τ) × ℕ → R) :
    schur κ z *ᵥ weylEval n κ y =
      weylEval n' κ fun x : ((τ : Φ) × n' τ) × ℕ ↦
        ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by
  simp [← schur_mulVec_weylEval h_fits, h_detExp]

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- For every array y over R with rows (τ, a), the kernel `SchurModule.weylKernel` at y lies in the module
∇ = `SchurModule.nablaFamily` of Borel semi-invariants: it is a substitution of the product of leading
minors `SchurModule.highestPoly`. -/
lemma weylKernel_mem_nablaFamily (y : ((τ : Φ) × n τ) × ℕ → R) :
    weylKernel n κ y ∈ nablaFamily R n κ := by
  rw [weylKernel, highestPoly]
  exact rowSubst_mem_nabla _ prod_tableauPoly_mem_nabla

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Let e_τ enumerate the rows at each place τ, and let y be the permutation array of e
(`MatrixAlgebra.permArray`): y((τ,a),k) is 1 if e_τ(a) = k and 0 otherwise. The kernel `SchurModule.weylKernel` at
y, evaluated at y, equals 1. -/
lemma GL.eval_weylKernel_permArray (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    (weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))).eval
      (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) =
      (1 : R) := by
  classical
  -- At y, the substituted array of the kernel is the identity matrix, whose leading minors are 1.
  simp [← eq_symm_apply, ← diagonal.eq_1, weylKernel, rowSubst, permArray, Fin.val_inj, highestPoly,
    tableauPoly, minor, AlgHom.map_det, Matrix.map, RingHom.map_det]

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Let e_τ enumerate the rows at each place τ, and let y be the permutation array of e
(`MatrixAlgebra.permArray`). Let i be a family of chosen standard fillings (`SchurModule.WeylIndexFamily`) in which
every entry of a column of height k of i_τ has position below k in the enumeration e_τ. Then the
basis vector b_i = `SchurModule.nablaBasis` is its value b_i(y) (`SchurModule.weylEval`) times the kernel
`SchurModule.weylKernel` at y. -/
lemma nablaBasis_eq_weylEval_smul_weylKernel_of_lt (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ)
    (h_lt : ∀ (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k),
      e τ ((i τ).val k j s) < k) :
    nablaBasis R n κ i =
      (weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i : R) •
        weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) := by
  classical
  -- The rows of each minor are among the first `k` rows, so the minor is its value at y times the
  -- leading minor of the substituted array, by multiplying determinants.
  -- (`prod_const` is left out: it turns the equal factors into a power before the determinants are
  -- multiplied)
  simp [nablaBasis, ← C_mul', ← prod_mul_distrib, ← det_mul, -prod_const, tableauPoly, minor,
    weylEval, RingHom.map_det, Matrix.map, permArray, weylKernel, rowSubst, Fin.val_inj,
    highestPoly, AlgHom.map_det]
  -- For each column, the matrix of variables is the product of the 0/1 matrix of the positions of
  -- its rows (the value at y) and the matrix of the substituted array.
  congr!
  ext a b
  -- In entry `(a, b)` of the product only the position of row `a` of the column contributes; it
  -- is below the height by `h_lt`.
  rw [mul_apply, sum_eq_ite ⟨_, h_lt ..⟩]
  · -- the term at that position is the variable of entry `(a, b)`
    aesop
  · -- the terms at the other positions are zero
    aesop

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Let e_τ enumerate the rows at each place τ, and let y be the permutation array of e
(`MatrixAlgebra.permArray`). If, for a family i of chosen standard fillings, some entry of a column of height
k of i_τ has position at least k in the enumeration e_τ, then the value b_i(y) of the basis vector
(`SchurModule.weylEval`) is zero. -/
lemma weylEval_permArray_eq_zero_of_le (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ) (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k)
    (h_le : k ≤ e τ ((i τ).val k j s)) :
    weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i = (0 : R) := by
  -- Row `s` of the minor of column `(τ, k, j)` is zero at `y`: its entry in a column `b < k` is
  -- 1 only if the position of the row is `b`, but that position is at least `k`.
  have h_minor : eval (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))
      (minor (m := Σ τ : Φ, n τ) R (Sigma.mk τ ∘ (i τ).val k j)) = 0 := by
    rw [minor, RingHom.map_det]
    apply det_eq_zero_of_row_eq_zero s
    intro b
    have h_ne : (e τ ((i τ).val k j s) : ℕ) ≠ b := by omega
    simp [h_ne]
  simp only [weylEval, nablaBasis, tableauPoly, map_prod]
  exact prod_eq_zero (mem_univ τ) (prod_eq_zero (mem_univ k) (prod_eq_zero (mem_univ j) h_minor))

/-- Let e_τ enumerate the rows at each place τ, let i be a family of chosen standard fillings
(`SchurModule.WeylIndexFamily`) with basis vector b_i = `SchurModule.nablaBasis`, and let φ be an R-linear form on
polynomials. Suppose that φ(b_i) ≠ 0 only when, at each row (τ, a), the number of entries of i_τ
equal to a (`SchurModule.tableauWeight`) is at least λ(τ, e_τ(a)), where λ = `MatrixAlgebra.diagramWeight`. Then
φ(b_i) = φ(k)·b_i(y), where y is the permutation array of e (`MatrixAlgebra.permArray`), k is the kernel
`SchurModule.weylKernel` at y, and b_i(y) = `SchurModule.weylEval`. -/
lemma map_nablaBasis_eq_map_weylKernel_mul_weylEval
    (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ) (φ : MatrixPoly (Σ τ : Φ, n τ) R →ₗ[R] R)
    (h_wt :
      φ (nablaBasis R n κ i) ≠ 0 →
      ∀ (τ : Φ) (a : n τ), diagramWeight (rankAt n) κ (τ, e τ a) ≤ tableauWeight i τ a) :
    φ (nablaBasis R n κ i) =
      φ (weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))) *
        weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i := by
  classical
  by_cases! h_lt : ∀ (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k),
      e τ ((i τ).val k j s) < k
  · -- Every column of height `k` has its entries among the first `k` rows.
    rw [nablaBasis_eq_weylEval_smul_weylKernel_of_lt e i h_lt, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨τ, k, j, s, h_le⟩ := h_lt
  rw [weylEval_permArray_eq_zero_of_le e i τ k j s h_le, mul_zero]
  -- If `φ` saw this basis product, equality would hold in `sum_tableauWeight_le` for the set `A`
  -- of the first `k` rows, so the entry `s` would lie in `A`, against `h_le`.
  by_contra h_ne
  let A : Finset (n τ) := (Iio k).map (e τ).symm.toEmbedding
  have h_ge : ∑ l ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, l⟩ ≤ ∑ a ∈ A, tableauWeight i τ a := by
    grw [← h_wt h_ne]
    simp [A, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, diagramWeight, Finsupp.single_apply,
      ite_and]
  have h_mem : (i τ).val k j s ∈ A := (sum_tableauWeight_le i τ A).2 h_ge k j s (by simp [A])
  exact h_le.not_gt (by simpa [A] using h_mem)

/-- The number of boxes in a one-row diagram is its width. -/
lemma oneRowBoxCount {a : ℕ} {m : Type} [Fintype m] {k : ℕ → ℕ}
    (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0) :
    ∑ h ∈ range (card m), h * k h = a := by
  grind [sum_eq_ite 1]

/-- Count how often each letter occurs in the row. -/
noncomputable def oneRowMonomial {a : ℕ} {m σ : Type} [Fintype m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0)
    (i : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k)) : Monomials σ a :=
  ⟨∑ h, ∑ j, ∑ s, Finsupp.single (q.symm ((i ()).val h j s)) 1,
    by simp [sum_comm (γ := σ), ← oneRowBoxCount h_card h_k_eq, sum_range, mul_comm]⟩

/-- Each one-row basis polynomial is the monomial of its counts in the first column. -/
lemma oneRowMonomial_nablaBasis {a : ℕ} {m σ : Type} [Fintype m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0)
    (i : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k)) :
    nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i =
      bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial (oneRowMonomial q h_card h_k_eq i) 1) := by
  simp [oneRowMonomial, nablaBasis, monomial_sum_one, ← X.eq_1, tableauPoly, minor]
  congr! with ⟨_ | _ | _⟩
  · simp [univ_eq_empty]
  · simp
  · grind [cases Fin]

/-- The standard one-row basis visits every monomial of the given degree exactly once. -/
lemma oneRowMonomial_bijective {a : ℕ} {m σ : Type} [Fintype m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0) :
    Function.Bijective (oneRowMonomial q h_card h_k_eq) := by
  let φ := oneRowMonomial q h_card h_k_eq
  have hφ (i : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k)) :
      nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i =
        bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial (φ i) 1) :=
    oneRowMonomial_nablaBasis q h_card h_k_eq i
  -- Distinct basis vectors are distinct monomials.
  have h_inj : Function.Injective φ := fun i j h_eq ↦
    (linearIndependent_nablaBasis (R := ℂ)).injective (by rw [hφ, hφ, h_eq])
  refine ⟨h_inj, ?_⟩
  · rintro ⟨d, hd⟩
    -- A monomial of degree `a` in the first column is semi-invariant of the right weight.
    have h_mem : bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial d 1) ∈
        nablaFamily ℂ (fun _ ↦ m) fun () ↦ k := by
      -- Only columns of height `1` count, `k 1 = a` of them: the weight is `a` at `((), 0)`.
      simp_all [mem_nabla, monomial_eq, borelMul, mul_pow, prod_pow_eq_pow_sum, prod_mul_distrib,
        diagramWeight]
      rw [sum_eq_ite 1]
      · simp [h_card, h_k_eq 1 one_pos h_card, mul_comm]
      · intro h h_mem_range h_ne_one
        rcases Nat.eq_zero_or_pos h with h_zero | h_pos
        · simp [h_zero]
        · simp [h_k_eq h h_pos (mem_range.mp h_mem_range), h_ne_one]
    -- so it is a combination `Σ_i c_i b_i` of the basis vectors, which are the monomials `φ i`.
    by_contra h_miss
    obtain ⟨c, h_sum⟩ : ∃ c : (WeylIndexFamily (fun _ : Unit ↦ m) fun () ↦ k) → ℂ,
        ∑ i, c i • nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i =
          bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial d 1) :=
      ⟨_, sum_coords_nablaBasis h_mem⟩
    -- Rename the variable `(q b, 0)` back to `b` and take the coefficient of `d`: it is `0` on the
    -- left, where no `φ i` is `d`, and `1` on the right.
    have h_coeff :
        (rename (fun x : ((_ : Unit) × m) × ℕ ↦ q.symm x.1.snd)
          (∑ i, c i • nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i)).coeff d =
        (rename (fun x : ((_ : Unit) × m) × ℕ ↦ q.symm x.1.snd)
          (bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial d 1))).coeff d := by
      rw [h_sum]
    have h_ne : ∀ i, (φ i : σ →₀ ℕ) ≠ d := fun i h_eq ↦ h_miss ⟨i, Subtype.ext h_eq⟩
    -- With the coefficients computed, `h_coeff` reads `0 = 1`.
    simp [hφ, rename_bind₁, h_ne] at h_coeff

/-- Identify the one-row Weyl basis with monomials. The inverse uses finite search for the unique
basis index with the given counts. -/
noncomputable def oneRowMonomialEquiv {a : ℕ} {m σ : Type} [Fintype m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0) :
    WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k) ≃ Monomials σ a where
  toFun := oneRowMonomial q h_card h_k_eq
  invFun := Fintype.bijInv (oneRowMonomial_bijective q h_card h_k_eq)
  left_inv := Fintype.leftInverse_bijInv (oneRowMonomial_bijective q h_card h_k_eq)
  right_inv := Fintype.rightInverse_bijInv (oneRowMonomial_bijective q h_card h_k_eq)

/-- In the monomial numbering, the one-row Schur matrix is the transposed symmetric power. -/
lemma oneRowMonomialEquiv_spec {a : ℕ} {m σ : Type} [Fintype m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0)
    (c : ℂ) (z : Matrix m m ℂ) (i j : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k)) :
    c ^ a * schur (fun () ↦ k) (fun _ ↦ z) i j =
      symPowMatrix a (c • zᵀ.submatrix q q)
        (oneRowMonomialEquiv q h_card h_k_eq j) (oneRowMonomialEquiv q h_card h_k_eq i) := by
  let φ := oneRowMonomial q h_card h_k_eq
  have h_size := oneRowBoxCount h_card h_k_eq
  have h_bij : Function.Bijective φ := oneRowMonomial_bijective q h_card h_k_eq
  have hφ (i : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k)) :
      nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i =
        bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial (φ i) 1) :=
    oneRowMonomial_nablaBasis q h_card h_k_eq i
  change _ = symPowMatrix a (c • zᵀ.submatrix q q) (φ j) (φ i)
  -- The scalar `c` comes out of the Schur matrix as `c ^ a` (`schur_smul`).
  have h_scalar : c ^ a * schur (fun () ↦ k) (fun _ ↦ z) i j =
      schur (fun () ↦ k) (fun () ↦ c • z) i j := by simp [schur_smul, h_size]
  rw [h_scalar]
  -- By `schur_eq_of_expansion`, the Schur matrix is the matrix that expands the substituted basis.
  apply congrFun₂ (schur_eq_of_expansion fun i ↦ ?_)
  let f : MvPolynomial σ ℂ := linSubst (c • zᵀ.submatrix q q) (monomial (φ i).1 1)
  have h_expand : ∑ β : Monomials σ a, f.coeff β • monomial β 1 = f :=
    sum_monomials_eq_of_isHomogeneous ((φ i).isHomogeneous_linSubst _)
  -- Substitute the first column of variables into this expansion of `f`.
  have h_subst : bind₁ (fun b ↦ X ((⟨(), q b⟩ : Σ _ : Unit, m), 0))
        (∑ β : Monomials σ a, f.coeff β • monomial β 1) =
      bind₁ (fun b ↦ X ((⟨(), q b⟩ : Σ _ : Unit, m), 0)) f := by rw [h_expand]
  -- Reindex the sum over monomials by the bijection `φ`.
  rw [← h_bij.sum_comp (fun β : Monomials σ a ↦ f.coeff β • monomial (β : σ →₀ ℕ) 1)] at h_subst
  simpa [f, hφ, monomial_eq, reindex_equiv q, symPowMatrix, linSubst, rowSubst] using h_subst

end SchurModule

/-! ## Continuity of Schur matrices -/

/-- Over a topological ring R, the Schur matrix S_κ(g) = `SchurModule.schur κ g` of a family g of square
matrices g_τ of size n_τ is continuous in g: by base change (`SchurModule.schur_map`) each of its entries is
a polynomial in the entries of g. -/
@[fun_prop]
lemma SchurModule.continuous_schur {Φ : Type} {n : Φ → Type} {κ : Φ → ℕ → ℕ} {R : Type} [Fintype Φ]
    [DecidableEq Φ] [∀ τ : Φ, Fintype (n τ)] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (schur κ : (∀ τ : Φ, Matrix (n τ) (n τ) R) →
      Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R) := by
  -- By base change (`schur_map`), the entries of `schur κ g` are the polynomial entries of the
  -- Schur matrix of the generic matrices `GL.genericMatrixAt R n`, evaluated at the entries of `g`.
  have h_eval (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
      (schur κ (GL.genericMatrixAt R n)).map (GL.evalMatrix g) = schur κ g := by
    simp [← schur_map .refl]
  refine .congr (continuous_matrix fun i j ↦ ?_) h_eval
  simp only [Matrix.map_apply, MvPolynomial.eval_eq]
  fun_prop
