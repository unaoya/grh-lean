module

public import Lib.General.Algebra.SeriesBounds
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Linear combinations and determinants of diagonal operators

Take operators that are diagonal in one basis, one for each basis vector. Some integral combination
has at every basis vector an eigenvalue of norm at least that of the operator chosen for it, since
finitely many hyperplanes do not cover a space over the infinite residue field of `ℚ̄_ℓ`.
-/

@[expose] public section

section DeterminantBound

open Module Matrix Finset Real NormedField Submodule MvPolynomial

/-- For a square array `l p k` of elements of `ℚ̄_ℓ` there are coefficients `d p` of norm at most
one such that, for every `k`, the combination `∑ p, l p k * d p` has norm at least `‖l k k‖`. -/
lemma New.Selmer.exists_integral_combination_norm_ge {ℓ : ℕ} [ThePrime ℓ] {m : ℕ}
    (l : Fin m → Fin m → PadicAlgCl ℓ) :
    ∃ d : Fin m → PadicAlgCl ℓ, (∀ p : Fin m, ‖d p‖ ≤ 1) ∧
      ∀ k : Fin m, ‖l k k‖ ≤ ‖∑ p : Fin m, l p k * d p‖ := by
  -- Take an integral point at which each linear form `F k` has norm at least that of each of its
  -- coefficients; the coefficient of `X k` in `F k` is `l k k`.
  let F (k : Fin m) : MvPolynomial (Fin m) (PadicAlgCl ℓ) := ∑ p : Fin m, l p k • X p
  obtain ⟨d, hd⟩ : ∃ d : Fin m → (valuation (K := PadicAlgCl ℓ)).valuationSubring,
      ∀ (k : Fin m) (s : Fin m →₀ ℕ),
        valuation ((F k).coeff s) ≤ valuation (eval (fun p ↦ (d p : PadicAlgCl ℓ)) (F k)) :=
    exists_val_coeff_le_val_eval valuation F
  refine ⟨fun p ↦ d p, fun p ↦ (d p).property, fun k ↦ ?_⟩
  have h_coeff : (F k).coeff (.single k 1) = l k k := by simp [F]
  rw [← h_coeff]
  simpa [F] using NNReal.coe_mono (hd k (.single k 1))

/-- The diagonal operator for a linear combination of eigenvalue lists is the same
linear combination of their operators in the given basis. -/
lemma New.Selmer.diagonal_toLin_sum_smul {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {m : ℕ} (b : Basis (Fin m) ℂ Z) (d : Fin m → ℂ) (l : Fin m → Fin m → ℂ) :
    Matrix.toLin b b (diagonal (fun k ↦ ∑ p : Fin m, d p * l p k)) =
      ∑ p : Fin m, d p • Matrix.toLin b b (diagonal (l p)) := by
  have h_apply (e : Fin m → ℂ) (k : Fin m) : Matrix.toLin b b (diagonal e) (b k) = e k • b k :=
    (hasEigenvector_toLin_diagonal e k b).apply_eq_smul
  refine b.ext fun k ↦ ?_
  simp only [h_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_smul, Finset.sum_smul]

/-- Let `Good` be a set of operators on `Z` that contains every combination of `m` of its members
with `ℓ`-adically integral coefficients. If for each `k` the operator that is diagonal in the basis
`b` with eigenvalues `l k` lies in `Good`, then some operator in `Good`, diagonal in `b`, has
eigenvalues `μ k` with `‖μ k‖ ≥ ‖l k k‖` for every `k`. Norms are `ℓ`-adic, through the fixed
isomorphism `ιℓ` from `ℂ` to `ℚ̄_ℓ`. -/
lemma New.Selmer.exists_diagonal_mem_norm_ge {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] {m : ℕ} (b : Basis (Fin m) ℂ Z) {Good : Set (Module.End ℂ Z)}
    (h_comb : ∀ (G : Fin m → Module.End ℂ Z) (d : Fin m → PadicAlgCl ℓ),
      (∀ p : Fin m, G p ∈ Good) → (∀ p : Fin m, ‖d p‖ ≤ 1) →
        ∑ p : Fin m, ιℓ.symm (d p) • G p ∈ Good)
    (l : Fin m → Fin m → ℂ) (h_good : ∀ k : Fin m, Matrix.toLin b b (diagonal (l k)) ∈ Good) :
    ∃ μ : Fin m → ℂ, Matrix.toLin b b (diagonal μ) ∈ Good ∧
      ∀ k : Fin m, ‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖ := by
  -- Take integral `d p` for which every `∑ p, l p k * d p` is as large as `l k k`. The operator
  -- with these eigenvalues is the combination of the given ones with coefficients `d p`.
  obtain ⟨d, hd_int, hd⟩ := exists_integral_combination_norm_ge fun p k ↦ ιℓ (l p k)
  let μ (k : Fin m) : ℂ := ∑ p : Fin m, ιℓ.symm (d p) * l p k
  have h_sum : Matrix.toLin b b (diagonal μ) =
      ∑ p : Fin m, ιℓ.symm (d p) • Matrix.toLin b b (diagonal (l p)) :=
    diagonal_toLin_sum_smul b (fun p ↦ ιℓ.symm (d p)) l
  have hμ (k : Fin m) : ιℓ (μ k) = ∑ p : Fin m, ιℓ (l p k) * d p := by simp [μ, mul_comm]
  exact ⟨μ, by simpa only [h_sum] using h_comb _ d h_good hd_int,
    fun k ↦ by simpa only [hμ] using hd k⟩

/-- Let `Λ` be an operator on a complex space `Z` of finite dimension `N`, and `ιℓ` the fixed
isomorphism from `ℂ` to `ℚ̄_ℓ`. If `c * ιℓ μ` has norm at least `ε` for every eigenvalue `μ` of
`Λ`, then `c ^ N * ιℓ (det Λ)` has norm at least `ε ^ N`. -/
lemma New.Selmer.pow_finrank_le_nnnorm_det {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (Λ : Module.End ℂ Z) (c : PadicAlgCl ℓ)
    {ε : NNReal} (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ε ≤ ‖c * ιℓ μ‖₊) :
    ε ^ finrank ℂ Z ≤ ‖c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ)‖₊ := by
  -- Over `ℂ` the determinant is the product of the roots of the characteristic polynomial, with
  -- multiplicity; these roots are the eigenvalues, and there are `finrank ℂ Z` of them.
  have h_card : Multiset.card Λ.charpoly.roots = finrank ℂ Z := by
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  have h_det : c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ) =
      (Λ.charpoly.roots.map fun μ ↦ c * ιℓ μ).prod := by
    rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_prod,
      Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, h_card]
  have h_norm : ‖(Λ.charpoly.roots.map fun μ ↦ c * ιℓ μ).prod‖₊ =
      (Λ.charpoly.roots.map fun μ ↦ ‖c * ιℓ μ‖₊).prod := by
    simp
  rw [h_det, h_norm, ← h_card, ← Multiset.card_map fun μ ↦ ‖c * ιℓ μ‖₊]
  refine Multiset.pow_card_le_prod (Multiset.forall_mem_map_iff.2 fun μ hμ ↦ h_eig μ ?_)
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly Λ μ).2 (Polynomial.isRoot_of_mem_roots hμ)

end DeterminantBound
