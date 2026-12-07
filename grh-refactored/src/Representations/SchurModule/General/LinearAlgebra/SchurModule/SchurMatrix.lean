module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurTableauBasis

/-!
# Schur matrices and their transformation laws

The basis expansion determines the Schur matrix. Its coefficients give the action of
diagonal matrices, and the resulting matrices commute with base change and multiplication.
-/

open FormalSeries MatrixAlgebra SchurModule

namespace MatrixAlgebra.FitsRanks
end MatrixAlgebra.FitsRanks

@[expose] public section

namespace SchurModule

open MvPolynomial Finset Matrix «GL» Submodule Equiv Fintype Function Sigma

variable {Φ : Type}
  {R S F : Type _} [CommRing R] [CommRing S] [Fintype Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : Φ → ℕ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) (x : ∀ τ : Φ, n τ → R)

variable [DecidableEq Φ]

/-! ### Characterisation of Schur matrices and diagonal matrices -/

open MatrixAlgebra.FitsRanks in
omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
/-- A family of row types fits itself: no height lies strictly between |n_τ| and |n_τ|. -/
@[simp]
lemma _root_.MatrixAlgebra.FitsRanks.refl : FitsRanks n n κ := by grind

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
/-- For equal row families no extra power of the determinants occurs. -/
@[simp]
lemma schurDetExp_self : schurDetExp n n κ = 0 := funext (by simp [schurDetExp])

omit [∀ τ : Φ, DecidableEq (n' τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Let M be a matrix whose row i gives coordinates of b'_i(zy) in the family
b_j(y)·∏_τ det(y_τ)^{d_τ}, with b, b' the basis products `SchurModule.nablaBasis` for the rows n and n' and
d = `MatrixAlgebra.schurDetExp`. Then M is the Schur matrix S_κ(z): the family is linearly independent, so
these coordinates are unique. -/
lemma GL.schur_eq_of_expansion {M : Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R}
    {z : ∀ τ : Φ, Matrix (n' τ) (n τ) R}
    (h_expand : ∀ i : WeylIndexFamily n' κ,
      ∑ j : WeylIndexFamily n κ, M i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    schur κ z = M := by
  -- Row `i` of either matrix holds coordinates of the same polynomial in an independent family.
  funext i
  apply (linearIndependent_nablaBasis_mul_detPow _).fintypeLinearCombination_injective
  exact (sum_schur_smul_eq_rowSubst_of_exists κ z i ⟨M i, h_expand i⟩).trans (h_expand i).symm

/-- The Schur matrix of diagonal matrices diag(x_τ) is diagonal; its entry at i is the product of
x_τ over all entries of the fillings i_τ. -/
@[local simp]
lemma schur_diagonal_eq_prod :
    schur κ (fun τ : Φ ↦ diagonal (x τ)) =
      diagonal fun i : WeylIndexFamily n κ ↦
        ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, x τ ((i τ).val h j s) := by
  -- Each minor of `b_i` is multiplied by the product of the `x` over its rows, and the
  -- determinant factor is trivial.
  refine schur_eq_of_expansion fun i ↦ ?_
  simp [diagonal, nablaBasis, rowSubst, ← prod_mul_distrib, tableauPoly, minor, detPow, ← C_mul',
    ← det_mul_column, AlgHom.map_det, Matrix.map]

/-- Weyl's character formula over ℂ, for polynomial weights and with the Vandermonde denominator
cleared. Let e_τ enumerate the a_τ rows at each place τ, let x_τ be complex numbers indexed by these
rows, and let λ = `MatrixAlgebra.diagramWeight`, so λ(τ, k) = Σ_{k<h<|n_τ|} κ_τ(h). The trace of the Schur
matrix `schur κ` of the diagonal matrices diag(x_τ), times the product over τ of the Vandermonde
determinants of x_τ ∘ e_τ, is the product over τ of the determinants of the matrices with (i, j)
entry x_τ(e_τ(i))^{λ(τ, a_τ − 1 − j) + j}. -/
lemma weyl_character {a : Φ → ℕ} (e : ∀ τ : Φ, Fin (a τ) ≃ n τ) (x : ∀ τ : Φ, n τ → ℂ) :
    (schur κ fun τ : Φ ↦ Matrix.diagonal (x τ)).trace *
        ∏ τ : Φ, (vandermonde (x τ ∘ e τ)).det =
      ∏ τ : Φ, det (of fun i j : Fin (a τ) ↦
        x τ (e τ i) ^ (diagramWeight (rankAt n) κ (τ, j.rev) + j)) := by
  -- At each place the character identity is part of the choice of the standard set. By
  -- `schur_diagonal_eq_prod` the trace is the product over the places of the sums over these sets.
  have h_place (τ : Φ) :
      (∑ T : BasisTableau (n τ) (rankAt n τ) (κ τ),
          ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, x τ (T.val h j s)) *
          (vandermonde (x τ ∘ e τ)).det =
        det (of fun i j : Fin (a τ) ↦
          x τ (e τ i) ^ (diagramWeight (rankAt n) κ (τ, j.rev) + j)) := by
    have h_card : a τ = rankAt n τ := by simpa using card_congr (e τ)
    -- The alternant of weight zero is the Vandermonde determinant, the other one that on the right.
    simpa [alternant, vandermonde, h_card, diagramWeight_apply] using
      sum_basisTableau_mul_alternant (M := rankAt n τ) (k := κ τ) (e τ) (x τ)
  have h_trace : (schur κ fun τ : Φ ↦ Matrix.diagonal (x τ)).trace =
      ∏ τ : Φ, ∑ T : BasisTableau (n τ) (rankAt n τ) (κ τ),
        ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, x τ (T.val h j s) := by
    rw [schur_diagonal_eq_prod, trace_diagonal, Fintype.prod_sum]
  rw [h_trace, ← prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ ↦ h_place τ

/-- The Schur matrix of a family of identity matrices is the identity matrix. -/
@[simp]
lemma schur_one (hg : ∀ τ : Φ, g τ = 1) : schur κ g = 1 := by
  -- With `g = 1` the substitution is the identity and there is no determinant factor.
  refine schur_eq_of_expansion fun i ↦ ?_
  simp [hg, rowSubst, Matrix.one_apply, detPow, minor]

/-- The Schur matrix of a tuple of diagonal matrices diag(x_τ) is diagonal, with i-th entry ∏_τ
∏_a x_τ(a)^{w}, where w is the number of entries equal to a in the filling i_τ. -/
lemma schur_diagonal :
    schur κ (fun τ : Φ ↦ Matrix.diagonal (x τ)) =
      Matrix.diagonal fun i : WeylIndexFamily n κ ↦
        ∏ τ : Φ, ∏ a : n τ, x τ a ^ tableauWeight i τ a := by
  -- (`sum_boole` is removed: it undoes `card_filter`)
  simp [tableauWeight, prod_comm (γ := n _), card_filter, -sum_boole, ← prod_pow_eq_pow_sum]

/-! ### Base change and multiplicativity -/

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- If the sizes fit κ, the weight of κ in the larger ranks is its weight in the smaller ranks plus
that of the power `schurDetExp n n' κ` of the determinants. -/
lemma GL.diagramWeight_eq_of_fitsRanks (h : FitsRanks n n' κ) :
    diagramWeight (rankAt n') κ =
      diagramWeight (rankAt n) κ +
        ∑ τ : Φ,
          schurDetExp n n' κ τ • ∑ i ∈ Finset.range (rankAt n τ), Finsupp.single ⟨τ, i⟩ 1 := by
  -- At `τ` the heights from `rankAt n τ` to `rankAt n' τ - 1` are new; by the hypothesis `h` only
  -- the height `rankAt n τ` can have columns, and `schurDetExp n n' κ τ` counts them.
  rw [diagramWeight, diagramWeight, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  obtain ⟨h_le, h_zero_between⟩ :
      rankAt n τ ≤ rankAt n' τ ∧ ∀ k ∈ Ioo (rankAt n τ) (rankAt n' τ), κ τ k = 0 := h τ
  grind [zero_smul, schurDetExp, sum_eq_ite (rankAt n τ), sum_range_add_sum_Ico _ h_le]

omit [∀ τ : Φ, DecidableEq (n' τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Assume `FitsRanks n n' κ`: for every τ, |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|.
Let b = `nablaBasis` for `n`, b' = `nablaBasis` for `n'`, and let d τ be κ_τ(|n_τ|) if
|n_τ| < |n'_τ| and 0 otherwise. Then for matrices z_τ of size n'_τ × n_τ, row `i` of the Schur
matrix `schur κ z` expresses b'_i(zy) as Σ_j S_{ij} b_j(y) ∏_τ det(y_τ)^{d τ}, where
y_{(τ,b),k} ↦ Σ_a z_τ(b,a) y_{(τ,a),k} defines zy and y_τ is the block of rows (τ, ·) and the first
|n_τ| columns. -/
@[simp ← low] lemma sum_schur_smul_nablaBasis (h : FitsRanks n n' κ)
    (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (i : WeylIndexFamily n' κ) :
    ∑ j : WeylIndexFamily n κ, schur κ z i j •
      (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
      rowSubst z (nablaBasis R n' κ i) := by
  -- The substituted polynomial is again semi-invariant, of the weight of the products on the left.
  have h_mem : rowSubst z (nablaBasis R n' κ i) ∈ nabla R Sigma.fst (diagramWeight (rankAt n) κ +
      ∑ τ : Φ, schurDetExp n n' κ τ • ∑ k ∈ range (rankAt n τ), Finsupp.single (τ, k) 1) := by
    rw [← diagramWeight_eq_of_fitsRanks h, nablaBasis]
    exact rowSubst_mem_nabla z prod_tableauPoly_mem_nabla
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (nabla_le_span_nablaBasis_mul_detPow _ h_mem)
  exact sum_schur_smul_eq_rowSubst_of_exists κ z i
    ⟨w, by simpa [Fintype.linearCombination_apply] using hw⟩

omit [∀ τ : Φ, DecidableEq (n' τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Base change: assume `FitsRanks n n' κ`, that is, for every τ, |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for
|n_τ| < h < |n'_τ|. Then for a ring homomorphism φ, the Schur matrix of φ(z) (φ applied entrywise)
is φ applied entrywise to the Schur matrix S_κ(z). Here S_κ(z) = `schur κ z` has as row i the
coordinates of b'_i(zy) in the family b_j(y) ∏_τ det(y_τ)^{d τ}, where b and b' are the `nablaBasis`
for `n` and `n'`, and d = `schurDetExp n n' κ`. -/
@[simp ←]
lemma schur_map (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    [FunLike F R S] [RingHomClass F R S] (φ : F) :
    schur κ (fun τ : Φ ↦ (z τ).map φ) = (schur κ z).map φ := by
  -- Apply `φ` to the coefficients in the expansion `sum_schur_smul_nablaBasis`.
  refine schur_eq_of_expansion fun i ↦ ?_
  simpa [rowSubst, map_bind₁, minor, ← C_mul', RingHom.map_det] using
    congrArg (MvPolynomial.map (φ : R →+* S)) (sum_schur_smul_nablaBasis h_fits z i)

omit [∀ τ : Φ, DecidableEq (n' τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Entrywise form of `SchurModule.schur_map`: φ applied to an entry of S_κ(z) is the same entry of the
Schur matrix of the matrices with entries φ(z_τ(a, b)). -/
lemma map_schur (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    [FunLike F R S] [RingHomClass F R S] (φ : F) (i : WeylIndexFamily n' κ)
      (j : WeylIndexFamily n κ) :
    φ (schur κ z i j) = schur κ (fun τ : Φ ↦ of fun (a : n' τ) (b : n τ) ↦ φ (z τ a b)) i j := by
  rw [← Matrix.map_apply (f := φ), ← schur_map h_fits z φ]
  rfl

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Assume `FitsRanks n n' κ`: at every place τ, |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for
|n_τ| < h < |n'_τ|. Let S_κ(z) = `schur κ z` be the matrix whose row i holds the coordinates of
b'_i(z y) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}, where b and b' are `nablaBasis` for n and n', and
d is `schurDetExp`. Then S_κ(g z) = S_κ(g) S_κ(z) for square matrices g_τ of size n'_τ and matrices
z_τ of size n'_τ × n_τ over R. -/
@[simp ←]
lemma schur_mul_left (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (g : ∀ τ : Φ, Matrix (n' τ) (n' τ) R) :
    (schur κ fun τ : Φ ↦ g τ * z τ) = schur κ g * schur κ z := by
  -- Substitute `g`, then `z` (`rowSubst_rowSubst`), and expand both times by
  -- `sum_schur_smul_nablaBasis`.
  refine schur_eq_of_expansion fun i ↦ ?_
  -- `g` is square, so its expansion has no determinant factor.
  have h_expand_g : rowSubst g (nablaBasis R n' κ i) =
      ∑ k : WeylIndexFamily n' κ, schur κ g i k • nablaBasis R n' κ k := by
    rw [← sum_schur_smul_nablaBasis FitsRanks.refl g i]
    simp only [schurDetExp_self, detPow_zero, mul_one]
  calc ∑ j : WeylIndexFamily n κ, (schur κ g * schur κ z) i j •
          (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ))
      = ∑ k : WeylIndexFamily n' κ, schur κ g i k • ∑ j : WeylIndexFamily n κ, schur κ z k j •
          (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) := by
        simpa only [Matrix.mul_apply, sum_smul, smul_sum, mul_smul] using sum_comm
    _ = ∑ k : WeylIndexFamily n' κ, schur κ g i k • rowSubst z (nablaBasis R n' κ k) := by
        simp only [sum_schur_smul_nablaBasis h_fits z]
    _ = rowSubst z (rowSubst g (nablaBasis R n' κ i)) := by simp [h_expand_g]
    _ = rowSubst (fun τ : Φ ↦ g τ * z τ) (nablaBasis R n' κ i) := rowSubst_rowSubst ..

omit [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Assume `FitsRanks n n' κ`: at every place τ, |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for
|n_τ| < h < |n'_τ|. Let S_κ(z) = `schur κ z` be the matrix whose row i holds the coordinates of
b'_i(z y) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}, where b and b' are `nablaBasis` for n and n', and
d_τ = `schurDetExp n n' κ τ` is κ_τ(|n_τ|) if |n_τ| < |n'_τ| and 0 otherwise. Then S_κ(z g) = ∏_τ
det(g_τ)^{d_τ} · S_κ(z) S_κ(g) for z_τ of size n'_τ × n_τ and square g_τ of size n_τ over R. -/
lemma schur_mul_right (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    schur κ (fun τ : Φ ↦ z τ * g τ) =
      (∏ τ : Φ, (g τ).det ^ schurDetExp n n' κ τ) • (schur κ z * schur κ g) := by
  -- Substitute `z`, then `g`, and expand both times by `sum_schur_smul_nablaBasis`; `g` multiplies
  -- the power of the determinants in the first expansion by the scalar (`rowSubst_detPow`).
  refine schur_eq_of_expansion fun i ↦ ?_
  calc ∑ j : WeylIndexFamily n κ, ((∏ τ : Φ, (g τ).det ^ schurDetExp n n' κ τ) •
          (schur κ z * schur κ g)) i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ))
      = ∑ k : WeylIndexFamily n κ, schur κ z i k •
          rowSubst g (nablaBasis R n κ k * detPow R n (schurDetExp n n' κ)) := by
        simpa [mul_sum, mul_left_comm, Matrix.mul_apply, sum_smul, sum_mul, smul_sum,
          ← mul_smul] using sum_comm
    _ = rowSubst g (rowSubst z (nablaBasis R n' κ i)) := by
        simp only [← sum_schur_smul_nablaBasis h_fits z i, map_sum, map_smul]
    _ = rowSubst (fun τ : Φ ↦ z τ * g τ) (nablaBasis R n' κ i) := rowSubst_rowSubst ..

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- The determinant exponent of the one-place families with the data at τ is that at τ. -/
private lemma schurDetExp_unit_eq (τ : Φ) :
    schurDetExp (fun _ : Unit ↦ n τ) (fun _ : Unit ↦ n' τ) (fun _ : Unit ↦ κ τ) () =
      schurDetExp n n' κ τ :=
  rfl

omit [∀ τ : Φ, DecidableEq (n' τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Assume `FitsRanks n n' κ`: at every place τ, |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for
|n_τ| < h < |n'_τ|. For matrices z_τ of size n'_τ × n_τ, row i of the Schur matrix `schur κ z` holds
the coordinates of b'_i(z y) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}, where b and b' are
`nablaBasis` for n and n', and d is `schurDetExp n n' κ`. Its (i, j) entry equals the product over τ
of the (i τ, j τ) entries of the one-place Schur matrices, namely those of the families over `Unit`
with data κ τ and z τ. -/
lemma schur_apply_eq_prod (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (i : WeylIndexFamily n' κ) (j : WeylIndexFamily n κ) :
    schur κ z i j =
      ∏ τ : Φ, schur (fun _ : Unit ↦ κ τ) (fun _ : Unit ↦ z τ) (fun _ : Unit ↦ i τ)
        fun _ : Unit ↦ j τ := by
  -- Check that the product of the one-place entries satisfies the expansion that characterises the
  -- Schur matrix (`schur_eq_of_expansion`): it is the product over `τ` of the one-place expansions.
  let S (τ : Φ) : Matrix (WeylIndexFamily (fun _ : Unit ↦ n' τ) fun _ : Unit ↦ κ τ)
      (WeylIndexFamily (fun _ : Unit ↦ n τ) fun _ : Unit ↦ κ τ) R :=
    schur (fun _ : Unit ↦ κ τ) fun _ : Unit ↦ z τ
  suffices h_schur : schur κ z = fun (i : WeylIndexFamily n' κ) (j : WeylIndexFamily n κ) ↦
      ∏ τ : Φ, S τ (fun _ : Unit ↦ i τ) fun _ : Unit ↦ j τ from congrFun₂ h_schur i j
  refine schur_eq_of_expansion fun i ↦ ?_
  have one_place (τ : Φ) :
      ∑ a : BasisTableau (n τ) (rankAt n τ) (κ τ), S τ (fun _ ↦ i τ) (fun _ ↦ a) •
          (nablaBasis R (fun _ : Unit ↦ n τ) (fun _ ↦ κ τ) (fun _ ↦ a) *
            detPow R _ (schurDetExp (fun _ ↦ n τ) (fun _ ↦ n' τ) fun _ ↦ κ τ)) =
        rowSubst (fun _ : Unit ↦ z τ) (nablaBasis R (fun _ ↦ n' τ) (fun _ ↦ κ τ) fun _ ↦ i τ) :=
    ((piUnique _).symm.sum_comp _).trans (sum_schur_smul_nablaBasis (fun _ : Unit ↦ h_fits τ)
      (fun _ : Unit ↦ z τ) fun _ : Unit ↦ i τ)
  -- Move each expansion into the variables of colour `τ`, multiply, and expand the product of sums.
  have h_prod :
      ∏ τ : Φ, rename (Prod.map (fun p : (Σ _ : Unit, n τ) ↦ (⟨τ, p.snd⟩ : Σ σ : Φ, n σ)) id)
          (∑ a : BasisTableau (n τ) (rankAt n τ) (κ τ), S τ (fun _ ↦ i τ) (fun _ ↦ a) •
            (nablaBasis R (fun _ : Unit ↦ n τ) (fun _ ↦ κ τ) (fun _ ↦ a) *
              detPow R _ (schurDetExp (fun _ ↦ n τ) (fun _ ↦ n' τ) fun _ ↦ κ τ))) =
        ∏ τ : Φ, rename (Prod.map (fun p : (Σ _ : Unit, n τ) ↦ (⟨τ, p.snd⟩ : Σ σ : Φ, n σ)) id)
          (rowSubst (fun _ : Unit ↦ z τ) (nablaBasis R (fun _ ↦ n' τ) (fun _ ↦ κ τ) fun _ ↦ i τ)) :=
    prod_congr rfl fun τ _ ↦ by rw [one_place τ]
  simpa [nablaBasis, rowSubst, prod_mul_distrib, tableauPoly, minor, detPow, ← C_mul',
    AlgHom.map_det, Matrix.map, prod_univ_sum, schurDetExp_unit_eq] using h_prod

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- If the sizes fit κ, scaling z_τ by t_τ scales S_κ(z) by the product of the t_τ^{|κ_τ|}, where
|κ_τ| = Σ_{h < |n'_τ|} h κ_τ(h) is the number of boxes at τ. -/
lemma schur_smul (h_fits : FitsRanks n n' κ) (t : Φ → R) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    (schur κ fun τ : Φ ↦ t τ • z τ) =
      (∏ τ : Φ, t τ ^ ∑ i ∈ range (rankAt n' τ), i * κ τ i) • schur κ z := by
  classical
  -- A scalar is a diagonal matrix, whose Schur matrix is again a scalar.
  simp [smul_eq_diagonal_mul, schur_mul_left h_fits, sum_range, ← pow_mul, ← prod_pow_eq_pow_sum]

end SchurModule
