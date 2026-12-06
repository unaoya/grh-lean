module

public import Foundations.LinearAlgebra.General.MatrixMinors.MinorProducts
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix

/-!
# Weyl coordinates of a single column

The evaluation vectors on unit columns give the coordinates of a polynomial
expanded in minors. For the determinant obtained by adjoining fixed columns,
their lengths give an upper bound on the squared Weyl norm.

## Relation to the literature

Source: undetermined. The proof uses Laplace expansion and the norm identity for evaluation vectors.
-/

open MatrixAlgebra SchurModule

@[expose] public section


noncomputable section

namespace SchurModule

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

open Matrix in
/-- For the weight with one column of height `h < card N` at `τ`, the kernel `weylKernel` at `y`
(the highest weight polynomial at `yᵀ x`) is the leading `h × h` minor of `yᵀ x` in block `τ`. -/
lemma eval_weylKernel_single_eq_det {N : Type} [Fintype N] [DecidableEq N] (τ : Φ) {h : ℕ}
    (h_lt : h < Fintype.card N) (y x : (Σ _ : Φ, N) × ℕ → ℂ) :
    (weylKernel (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) y).eval x =
      (of fun a b : Fin h ↦ ∑ u : N, y (⟨τ, u⟩, a) * x (⟨τ, u⟩, b)).det := by
  -- Of the leading minors in `highestPoly`, only the one of size `h` at `τ` has nonzero exponent.
  simp [weylKernel, highestPoly, tableauPoly, minor, det_apply, rowSubst,
    Fin.val_eq_val _ ⟨h, h_lt⟩, Pi.single_apply, ite_apply, apply_ite]

open Matrix in
/-- At every place, put the unit columns indexed by `S` in the first `h` columns.
All later columns are zero. -/
noncomputable def singleColumnUnit {N : Type} [Fintype N] [LinearOrder N] [DecidableEq N] {h : ℕ} (S : Set.powersetCard N h) : (Σ _ : Φ, N) × ℕ → ℂ := fun (⟨_, u⟩, a) ↦
    if ha : a < h then (1 : Matrix N N ℂ) u (enumSubset S ⟨a, ha⟩) else 0

/-- Write `κ = Pi.single τ (Pi.single h 1)` and let `E_S` be the submatrix of the identity formed
by the columns in `S`. The Weyl vector is `∑ S, F E_S • weylEval (fun _ ↦ N) κ (singleColumnUnit S)`. -/
noncomputable def singleColumnCoefficients {N : Type} [Fintype N] [LinearOrder N] [DecidableEq N]
    (τ : Φ) {h : ℕ} (F : Matrix N (Fin h) ℂ → ℂ) :
    WeylIndex N (Pi.single τ (Pi.single h 1) : Φ → ℕ → ℕ) → ℂ :=
  ∑ S : Set.powersetCard N h, F ((1 : Matrix N N ℂ).submatrix id (enumSubset S)) •
    weylEval (fun _ ↦ N) (Pi.single τ (Pi.single h 1)) (SchurModule.singleColumnUnit S)

open Matrix in
/-- If `F` has the stated minor expansion, the polynomial of the single-column coefficients
evaluates to `F` on the first `h` columns at `τ`. Their squared Weyl norm is
`∑ S, ‖F E_S‖ ^ 2`, where `E_S` is the submatrix of the identity on the columns in `S`. -/
lemma singleColumnCoefficients_spec {N : Type} [Fintype N] [LinearOrder N] [DecidableEq N]
    (τ : Φ) {h : ℕ} (h_lt : h < Fintype.card N) (F : Matrix N (Fin h) ℂ → ℂ)
    (h_expand : ∀ X : Matrix N (Fin h) ℂ, F X = ∑ S : Set.powersetCard N h,
      (X.submatrix (enumSubset S) id).det * F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))) :
    let ξ := SchurModule.singleColumnCoefficients τ F
    (∀ x : (Σ _ : Φ, N) × ℕ → ℂ,
        (toPoly (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) ξ).eval x =
          F (.of fun (u : N) (a : Fin h) ↦ x (⟨τ, u⟩, a))) ∧
      weylNormSq ξ = ∑ S : Set.powersetCard N h,
        ‖F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))‖ ^ 2 := by
  intro ξ
  let κ : Φ → ℕ → ℕ := Pi.single τ (Pi.single h 1)
  let c (S : Set.powersetCard N h) : ℂ := F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))
  have h_coeff : ξ = ∑ S, c S • weylEval (fun _ ↦ N) κ (SchurModule.singleColumnUnit S) := rfl
  have h_minor (S : Set.powersetCard N h) (x : (Σ _ : Φ, N) × ℕ → ℂ) :
      (weylKernel (fun _ ↦ N) κ (SchurModule.singleColumnUnit S)).eval x =
        ((of fun u (a : Fin h) ↦ x (⟨τ, u⟩, a)).submatrix (enumSubset S) id).det := by
    rw [eval_weylKernel_single_eq_det τ h_lt]
    simp [SchurModule.singleColumnUnit, one_apply, Matrix.submatrix]
  have h_eval (x : (Σ _ : Φ, N) × ℕ → ℂ) :
      (toPoly (fun _ ↦ N) κ ξ).eval x = F (.of fun u a ↦ x (⟨τ, u⟩, a)) := by
    rw [h_expand, h_coeff]
    simp [c, toPoly_weylEval, MvPolynomial.smul_eval, h_minor, mul_comm]
  refine ⟨h_eval, ?_⟩
  -- Pairing with the evaluation vector on the unit columns gives the value `c S` there.
  have h_pair (S : Set.powersetCard N h) :
      weylEval (fun _ ↦ N) κ (SchurModule.singleColumnUnit S) ⬝ᵥ (weylGram (fun _ ↦ N) κ).map (↑) *ᵥ ξ = c S := by
    simp [← GL.eval_toPoly, h_eval, c, SchurModule.singleColumnUnit, Matrix.submatrix, Matrix.one_apply]
  have h_unit (S : Set.powersetCard N h) :
      star (SchurModule.singleColumnUnit (Φ := Φ) S) = SchurModule.singleColumnUnit S := by
    ext ⟨⟨τ', u⟩, a⟩
    simp [SchurModule.singleColumnUnit, one_apply, apply_dite (starRingEnd ℂ), apply_ite (starRingEnd ℂ)]
  have h_star : star ξ = ∑ S, star (c S) • weylEval (fun _ ↦ N) κ (SchurModule.singleColumnUnit S) := by
    rw [h_coeff]
    simp_rw [star_sum, star_smul, GL.star_weylEval, h_unit]
  have h_sum : star ξ ⬝ᵥ (weylGram (fun _ ↦ N) κ).map (↑) *ᵥ ξ = ∑ S, star (c S) * c S := by
    simp_rw [h_star, sum_dotProduct, smul_dotProduct, h_pair, smul_eq_mul]
  rw [weylNormSq, h_sum]
  simp [c, Complex.conj_mul', ← Complex.ofReal_pow]

open Matrix in
/-- Determinant of the matrix completed with the columns of `Z`. -/
noncomputable def completedColumnDet {a N c : Type} [Fintype a] [DecidableEq a]
    [Fintype N] [DecidableEq N] [Fintype c]
    {h : ℕ} (e : a ⊕ N ≃ Fin h ⊕ c) (Z : Matrix (a ⊕ N) c ℂ) (X : Matrix N (Fin h) ℂ) : ℂ :=
  ((fromCols (((1 : Matrix (a ⊕ N) (a ⊕ N) ℂ).submatrix id Sum.inr) * X) Z).submatrix id e).det

/-- Weyl coordinates of the completed determinant. -/
noncomputable def completedColumnCoeffs {a N c : Type} [Fintype a] [DecidableEq a]
    [Fintype N] [DecidableEq N] [Fintype c] (τ : Φ)
    {h : ℕ} (e : a ⊕ N ≃ Fin h ⊕ c) (Z : Matrix (a ⊕ N) c ℂ) :=
  letI : LinearOrder N := .lift' (Fintype.equivFin N) (Equiv.injective _)
  singleColumnCoefficients τ (completedColumnDet e Z)

open Matrix in
/-- Take the weight whose diagram is one column of height `h < card N` at the place `τ` in `Φ` and
is empty at the other places; `WeylIndex` indexes a basis of its Weyl module. The determinant of the
matrix `((0; X) | Z)`, with variables `X` in `h` columns and with columns indexed through `e`, is
the polynomial `toPoly ξ` = ∑ (G ξ)ᵢ bᵢ of a vector `ξ`, where G is the Gram matrix and the bᵢ are
the basis products of minors. The squared norm `weylNormSq ξ` = ξ* G ξ is at most the product of the
squared lengths of the columns of `Z`. -/
lemma completedColumnCoeffs_spec {a N c : Type} [Fintype a] [DecidableEq a]
    [Fintype N] [DecidableEq N] [Fintype c] (τ : Φ) {h : ℕ} (h_lt : h < Fintype.card N)
    (e : a ⊕ N ≃ Fin h ⊕ c) (Z : Matrix (a ⊕ N) c ℂ) :
    let ξ := completedColumnCoeffs τ e Z
    (∀ x : (Σ _ : Φ, N) × ℕ → ℂ,
      (toPoly (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) ξ).eval x =
        (((fromRows 0 (of fun (u : N) (b : Fin h) ↦ x (⟨τ, u⟩, b))).fromCols Z).submatrix
          id e).det) ∧
    weylNormSq ξ ≤ ∏ b : c, ∑ x : a ⊕ N, ‖Z x b‖ ^ 2 := by
  -- Expand along the first `h` columns. Up to sign the coordinates are the complementary minors;
  -- the Cauchy–Binet formula and Hadamard's inequality bound the sum of their squared moduli.
  let _ : LinearOrder N := .lift' (Fintype.equivFin N) (Equiv.injective _)
  let one : Matrix (a ⊕ N) (a ⊕ N) ℂ := 1
  let F (X : Matrix N (Fin h) ℂ) : ℂ :=
    ((fromCols (one.submatrix id Sum.inr * X) Z).submatrix id e).det
  have h_rows (X : Matrix N (Fin h) ℂ) : one.submatrix id Sum.inr * X = fromRows 0 X := by
    ext (u | u) b <;> simp [one, mul_apply, one_apply]
  have h_unit (S : Set.powersetCard N h) :
      one.submatrix id Sum.inr * (1 : Matrix N N ℂ).submatrix id (enumSubset S) =
        one.submatrix id (Sum.inr ∘ enumSubset S) := by
    ext
    simp [mul_apply, one_apply]
  have h_expand (X : Matrix N (Fin h) ℂ) : F X = ∑ S : Set.powersetCard N h,
      (X.submatrix (enumSubset S) id).det *
        F ((1 : Matrix N N ℂ).submatrix id (enumSubset S)) := by
    simp only [F, h_unit]
    exact det_fromCols_eq_sum_minors e Sum.inr X Z
  have spec := singleColumnCoefficients_spec τ h_lt F h_expand
  set ξ := singleColumnCoefficients τ F
  obtain ⟨h_eval, h_norm⟩ := spec
  change (∀ x, (toPoly _ _ ξ).eval x = _) ∧ weylNormSq ξ ≤ _
  refine ⟨fun x ↦ by simp only [h_eval, F, h_rows], ?_⟩
  calc weylNormSq ξ = ∑ S : Set.powersetCard N h,
        ‖((fromCols (one.submatrix id (Sum.inr ∘ enumSubset S)) Z).submatrix id e).det‖ ^ 2 := by
        simp only [h_norm, F, h_unit]
    _ ≤ ∏ b, ∑ x, ‖Z x b‖ ^ 2 := sum_norm_det_fromCols_sq_le e .inr Z

end SchurModule
