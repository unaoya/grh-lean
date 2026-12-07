module

public import Representations.SchurModule.LinearAlgebra.LeviSchur.PolynomialConjugation

/-!
# Tensor products of linear forms on polynomial rings

Tensor products of linear forms act on the polynomial blocks and on their monomials.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section


noncomputable section

namespace SchurModule

open MvPolynomial Matrix IsLocalRing Function Module PiTensorProduct Finset Fintype Ideal Average

/-! ### Tensor products of linear forms on polynomials -/

section TensorDual

variable {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A linear form on polynomials is determined by its values on the monomials. -/
lemma map_eq_sum_coeff_mul (m : Dual R (MvPolynomial σ R)) (ψ : MvPolynomial σ R) :
    m ψ = ∑ α ∈ ψ.support, ψ.coeff α * m (monomial α 1) := by
  conv_lhs => rw [ψ.as_sum, map_sum]
  exact sum_congr rfl fun α _ ↦ by
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- If for each exponent `α` either `z` divides the coefficient of `α` in `ψ` or the linear form `m`
vanishes on the monomial of exponent `α`, then `z` divides `m ψ`. -/
lemma dvd_map_of_forall_monomial {m : Dual R (MvPolynomial σ R)} {ψ : MvPolynomial σ R} {z : R}
    (h_all : ∀ α : σ →₀ ℕ, ¬z ∣ ψ.coeff α → m (monomial α 1) = 0) : z ∣ m ψ := by
  rw [map_eq_sum_coeff_mul]
  exact dvd_sum fun α _ ↦ by
    by_cases h_dvd : z ∣ ψ.coeff α <;> simp [h_all α, h_dvd, dvd_mul_of_dvd_left]

/-- The tensor product of linear forms `l j` on polynomials in disjoint blocks of variables: the
product of the forms on `⨂_ι R[X_σ]`, pulled back along `R[X_{ι × σ}] → ⨂_ι R[X_σ]`. -/
def tensorDual (l : ι → Dual R (MvPolynomial σ R)) : Dual R (MvPolynomial (ι × σ) R) :=
  dualDistrib (tprod R l) ∘ₗ
    (aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2) :
      MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R).toLinearMap

/-- On a product of polynomials `f j`, one in each block, the tensor product of the forms `l j` is
the product of the values `l j (f j)`. -/
lemma tensorDual_prod_rename (l : ι → Dual R (MvPolynomial σ R)) (f : ι → MvPolynomial σ R) :
    tensorDual l (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = ∏ j : ι, l j (f j) := by
  let Ψ : MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R :=
    aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2)
  have h_block (j : ι) : Ψ.comp (rename fun v : σ ↦ (j, v)) =
      singleAlgHom (A := fun _ : ι ↦ MvPolynomial σ R) j := algHom_ext fun v ↦ by simp [Ψ]
  have hΨ : Ψ (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = tprod R f := by
    simp [← Ψ.comp_apply, h_block, ← tprod_prod, univ_prod_mulSingle]
  rw [tensorDual, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΨ, dualDistrib_apply]

/-- On the monomial of exponent `ν`, the tensor product of the forms `l j` is the product of the
values of `l j` at the monomials of exponent `ν.curry j`, the parts of `ν` in the blocks. -/
lemma tensorDual_monomial (l : ι → Dual R (MvPolynomial σ R)) (ν : ι × σ →₀ ℕ) :
    tensorDual l (monomial ν 1) = ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  have h_exponents : (∑ j : ι, Finsupp.mapDomain (Prod.mk j) (ν.curry j)) = ν := by
    ext ⟨i, s⟩
    rw [Finset.sum_apply', Finset.sum_eq_single i]
    · exact Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ congrArg Prod.snd h) _ s
    · intro j _ hji
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨t, h⟩
      exact hji (congrArg Prod.fst h)
    · simp
  rw [← tensorDual_prod_rename]
  simp_rw [rename_monomial]
  rw [← monomial_sum_one, h_exponents]

/-- The value of the tensor product of the forms `l j` at `f` is the sum over the monomials of `f`
of the coefficient times the product of the values of the `l j` at the parts of the monomial. -/
lemma tensorDual_eq_sum (l : ι → Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    tensorDual l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp only [map_eq_sum_coeff_mul (tensorDual l) f, tensorDual_monomial]

/-- If the form in each block is `evalAtOne z`, that is `z` times the evaluation at the identity
matrix, then the tensor product of the forms is `z` to the number of blocks times the evaluation at
the identity matrix in every block. -/
lemma tensorDual_evalAtOne {k : ℕ} {A : Type} [CommRing A] (z : A)
    (f : MvPolynomial (ι × Fin k × Fin k) A) :
    tensorDual (fun _ : ι ↦ evalAtOne z) f = z ^ Fintype.card ι *
      eval (fun v : ι × Fin k × Fin k ↦ vec (1 : Matrix (Fin k) (Fin k) A) v.2) f := by
  rw [tensorDual_eq_sum, eval_eq', mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp [evalAtOne_apply, eval_monomial, prod_prod_type, prod_mul_distrib, mul_left_comm]

/-- Apply the forms `l i` in all blocks `i ≠ j` of variables; a polynomial in the block `j`
remains. A monomial of exponent `ν` gives the product of the values of the `l i` at its parts
`ν.curry i`, times the monomial of exponent `ν.curry j`. -/
def tensorDualExcept (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : MvPolynomial (ι × σ) R) :
    MvPolynomial σ R :=
  ∑ ν ∈ f.support,
    (f.coeff ν * ∏ i ∈ univ.erase j, l i (monomial (ν.curry i) 1)) • monomial (ν.curry j) 1

/-- Applying a form `m` to `tensorDualExcept l j f`, the polynomial left in the block `j` after the
forms `l i` are applied in the other blocks, gives `tensorDual (update l j m) f`: the tensor product
of the forms with `l j` replaced by `m`. -/
lemma map_tensorDualExcept (l : ι → Dual R (MvPolynomial σ R)) (j : ι)
    (m : Dual R (MvPolynomial σ R)) (f : MvPolynomial (ι × σ) R) :
    m (tensorDualExcept l j f) = tensorDual (update l j m) f := by
  rw [tensorDual_eq_sum, tensorDualExcept, map_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  have h_rest : ∀ i ∈ univ.erase j, update l j m i = l i :=
    fun i hi ↦ update_of_ne (ne_of_mem_erase hi) m l
  simp +contextual [← prod_erase_mul _ _ (mem_univ j), h_rest, mul_assoc]

open scoped Classical in
/-- Monomials surviving the contractions outside block `j`, with the specified block and
coefficient not divisible by `z`. -/
noncomputable def exceptionalExponents (l : ι → Dual R (MvPolynomial σ R)) (j : ι)
    (f : MvPolynomial (ι × σ) R) (z : R) (α : σ →₀ ℕ) : Finset (ι × σ →₀ ℕ) :=
  f.support.filter fun ν ↦ ν.curry j = α ∧ ¬z ∣ f.coeff ν ∧
    ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0

lemma exceptionalExponents_spec {l : ι → Dual R (MvPolynomial σ R)} {j : ι}
    {f : MvPolynomial (ι × σ) R} {z : R} {α : σ →₀ ℕ} {ν : ι × σ →₀ ℕ}
    (hν : ν ∈ exceptionalExponents l j f z α) :
    ν.curry j = α ∧ ¬z ∣ f.coeff ν ∧ ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := by
  classical
  exact (Finset.mem_filter.1 hν).2

/-- If the contraction fails divisibility, the exceptional support is nonempty. -/
lemma exceptionalExponents_nonempty {l : ι → Dual R (MvPolynomial σ R)} {j : ι}
    {f : MvPolynomial (ι × σ) R} {z : R} {α : σ →₀ ℕ}
    (h_coeff : ¬z ∣ (tensorDualExcept l j f).coeff α) :
    (exceptionalExponents l j f z α).Nonempty := by
  classical
  by_contra h
  apply h_coeff
  simp only [tensorDualExcept, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul]
  refine dvd_sum fun ν hν ↦ ?_
  by_cases h_part : ν.curry j = α
  · by_cases h_dvd : z ∣ f.coeff ν
    · simpa [h_part] using h_dvd.mul_right _
    · have h_not : ¬ ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 :=
        fun hn ↦ h ⟨ν, Finset.mem_filter.2 ⟨hν, h_part, h_dvd, hn⟩⟩
      push Not at h_not
      obtain ⟨i, hi, h_zero⟩ := h_not
      rw [prod_eq_zero (mem_erase.2 ⟨hi, mem_univ i⟩) h_zero]
      simp
  · simp [h_part]

/-- The polynomial in the block `j` that remains of `f` after the forms `l i` are applied in the
blocks `i ≠ j` has at most the degree of `f` in the block `j`. -/
lemma tensorDualExcept_mem_restrictTotalDegree (l : ι → Dual R (MvPolynomial σ R)) (j : ι)
    {f : MvPolynomial (ι × σ) R} {D : ℕ}
    (h_degree : ∀ ν : ι × σ →₀ ℕ, f.coeff ν ≠ 0 → (ν.curry j).degree ≤ D) :
    tensorDualExcept l j f ∈ restrictTotalDegree σ R D := by
  exact Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ <| (mem_restrictTotalDegree ..).2 <|
    (totalDegree_monomial_le _ _).trans (h_degree ν (mem_support_iff.1 hν))

end TensorDual

end SchurModule

end
