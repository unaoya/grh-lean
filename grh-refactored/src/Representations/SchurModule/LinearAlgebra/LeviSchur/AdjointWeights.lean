module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic
public import Foundations.PowerSeries.General.Algebra.SymmetricPowerMatrices

/-!
# Adjoint weights for polynomial substitutions

Valuation bounds for multinomial coefficients give weights for pairing dual substitutions.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section


namespace SchurModule.Average

open MvPolynomial Matrix IsLocalRing Finsupp Module LinearMap Submodule Finset Nat Fintype

/-! ### Multinomial coefficients and adjoint substitutions -/

/-- Let the prime `p` be a non-unit of the valuation domain `O`. A binomial coefficient with upper
index `< p ^ f` divides `p ^ f` in `O`. -/
lemma cast_choose_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {f n m : ℕ} (h_lt : n + m < p ^ f) :
    ((n + m).choose n : O) ∣ p ^ f := by
  -- The coefficient `c` is a unit times `p ^ v`, where `v ≤ f` is its `p`-adic valuation.
  set c : ℕ := (n + m).choose n
  have h_coprime : p.Coprime (ordCompl[p] c) :=
    coprime_ordCompl hp_prime (choose_ne_zero le_self_add)
  have h_unit : IsUnit ((ordCompl[p] c : ℕ) : O) :=
    notMem_maximalIdeal.1 (Ideal.IsPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp)
  have h_le : c.factorization p ≤ f :=
    calc c.factorization p ≤ log p (n + m) := factorization_choose_le_log
      _ ≤ log p (p ^ f) := log_mono_right h_lt.le
      _ = f := log_pow hp_prime.one_lt f
  rw [← ordProj_mul_ordCompl_eq_self c p, cast_mul, cast_pow, h_unit.mul_right_dvd]
  exact pow_dvd_pow (p : O) h_le

/-- Let the prime `p` be a non-unit of the valuation domain `O`. A multinomial coefficient over `s`
of total degree `< p ^ f` divides `p ^ (#s * f)` in `O`. -/
lemma cast_multinomial_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {κ : Type*} {f : ℕ} (s : Finset κ) (α : κ → ℕ)
    (h_lt : ∑ i ∈ s, α i < p ^ f) : (multinomial s α : O) ∣ p ^ (#s * f) := by
  -- The coefficient is a product of `#s` binomial coefficients.
  induction s using cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [multinomial_cons, cast_mul, card_cons, Nat.add_one_mul, pow_add, mul_comm]
    exact mul_dvd_mul (ih (by grind)) (cast_choose_dvd_pow hp_prime hp (by simpa using h_lt))

/-- Give the polynomials in the variables `σ` the bilinear form for which monomials are orthogonal
and `⟨x ^ α, x ^ α⟩ = η α`. The weights `η` are adjoint weights if, for every matrix `A`, the linear
substitutions of the variables (`linSubst`) by `A` and by `Aᵀ` are adjoint for this form. -/
def IsAdjointWeight {O σ : Type} [CommRing O] [Fintype σ] (η : (σ →₀ ℕ) → O) : Prop :=
  ∀ (A : Matrix σ σ O) (α β : σ →₀ ℕ),
    (linSubst A (monomial β 1)).coeff α * η α = η β * (linSubst Aᵀ (monomial α 1)).coeff β

/-- The linear substitutions (`linSubst`) of the variables `σ` by a matrix `A` and by `Aᵀ` have
matrices in the monomial basis that are transposes of each other up to the factors
`α! = ∏ i, (α i)!`. This is their adjointness for `fockPairing`, the bilinear form with
`⟨x ^ α, x ^ α⟩ = α!`, written out for two monomials. -/
lemma prod_factorial_mul_coeff_linSubst {O σ : Type} [CommRing O] [Fintype σ] (A : Matrix σ σ O)
    (α β : σ →₀ ℕ) :
    (∏ i : σ, (α i)! : ℕ) * (linSubst A (monomial β 1)).coeff α =
      (∏ i : σ, (β i)! : ℕ) * (linSubst Aᵀ (monomial α 1)).coeff β := by
  classical
  have h_pairing (γ : σ →₀ ℕ) (g : MvPolynomial σ O) :
      fockPairing O (monomial γ 1) g = (∏ i : σ, (γ i)! : ℕ) * g.coeff γ := by
    simp [fockPairing_monomial, prod_fintype]
  rw [← h_pairing, ← h_pairing, fockPairing_linSubst, fockPairing_comm]

/-- A linear substitution of the variables preserves the degree: the image of the monomial `δ` has
no monomial `γ` of another degree. -/
lemma coeff_linSubst_monomial_eq_zero {O σ : Type} [CommRing O] [Fintype σ] (B : Matrix σ σ O)
    {γ δ : σ →₀ ℕ} (h_ne : ∑ i : σ, γ i ≠ ∑ i : σ, δ i) :
    (linSubst B (monomial δ 1)).coeff γ = 0 := by
  classical exact (Monomials.isHomogeneous_linSubst B
    (⟨δ, by simp⟩ : Monomials σ (∑ i : σ, δ i))).coeff_eq_zero (by rwa [degree_eq_sum])

/-- In the allowed degrees, divide the prime power by the multinomial by removing its
`p`-part from the exponent and inverting its prime-to-`p` part. Use zero in higher degrees. -/
noncomputable def adjointWeight (O : Type) [CommRing O] {σ : Type} [Fintype σ] (p f : ℕ)
    (γ : σ → ℕ) : O :=
  if ∑ i, γ i < p ^ f then
    let c := multinomial univ γ
    (p : O) ^ (card σ * f - c.factorization p) * Ring.inverse (ordCompl[p] c : O)
  else 0

/-- Let `O` be a valuation domain of characteristic `0` in which the prime `p` is not a unit. There
are weights `η γ ∈ O` of the monomials in the variables `σ`, with
`p ^ (#σ * f) = multinomial γ * η γ` in degree `< p ^ f`, such that the symmetric bilinear form with
the diagonal values `η γ` is invariant in the sense that linear substitutions by a matrix and by its
transpose are adjoint for it (`IsAdjointWeight`). -/
lemma adjointWeight_spec {O : Type} (σ : Type) [CommRing O] [Fintype σ] [IsDomain O]
    [CharZero O] [ValuationRing O] {p : ℕ} (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) (f : ℕ) :
    let η : (σ →₀ ℕ) → O := fun γ ↦ adjointWeight O p f γ
    (∀ γ : σ →₀ ℕ, γ.degree < p ^ f → (p : O) ^ (Fintype.card σ * f) = γ.multinomial * η γ) ∧
      IsAdjointWeight η := by
  classical
  -- `η γ` is `p ^ (card σ * f)` over the multinomial coefficient in degree `< p ^ f`, else `0`.
  let η := adjointWeight O (σ := σ) p f
  have hη (γ : σ → ℕ) :
      (if ∑ i, γ i < p ^ f then (p : O) ^ (card σ * f) else 0) = multinomial univ γ * η γ := by
    let c := multinomial univ γ
    by_cases h_lt : ∑ i, γ i < p ^ f
    · have hc : p.Coprime (ordCompl[p] c) := coprime_ordCompl hp_prime (multinomial_pos univ γ).ne'
      have hu : IsUnit (ordCompl[p] c : O) :=
        notMem_maximalIdeal.1 (Ideal.IsPrime.notMem_of_isCoprime_of_mem hc.cast hp)
      have hc_eq : (c : O) = (p : O) ^ c.factorization p * (ordCompl[p] c : O) := by
        exact_mod_cast (ordProj_mul_ordCompl_eq_self c p).symm
      have hd : (c : O) ∣ (p : O) ^ (card σ * f) :=
        cast_multinomial_dvd_pow hp_prime hp univ γ h_lt
      have hv : c.factorization p ≤ card σ * f :=
        (_root_.pow_dvd_pow_iff (cast_ne_zero.mpr hp_prime.ne_zero) hp).mp
          ((dvd_mul_right _ _).trans (hc_eq ▸ hd))
      simp only [ite_eq_left h_lt, η, adjointWeight]
      change _ = (c : O) * ((p : O) ^ (card σ * f - c.factorization p) * Ring.inverse (ordCompl[p] c : O))
      rw [hc_eq]
      calc _ = (p : O) ^ c.factorization p * p ^ (card σ * f - c.factorization p) := by
             rw [← pow_add, Nat.add_sub_of_le hv]
           _ = _ := by rw [← mul_one (_ * _), ← Ring.mul_inverse_cancel _ hu]; ring
    · simp [η, adjointWeight, h_lt]
  change (∀ γ : σ →₀ ℕ, γ.degree < p ^ f → (p : O) ^ (card σ * f) = γ.multinomial * η γ) ∧
    IsAdjointWeight (fun γ ↦ η γ)
  refine ⟨fun γ hγ ↦ ?_, fun A α β ↦ ?_⟩
  · rw [multinomial_eq_of_support_subset (subset_univ _), ← hη γ, ← degree_eq_sum, ite_eq_left hγ]
  by_cases h_deg : ∑ i, α i = ∑ i, β i
  · -- Multiply by the factorial of the common degree and use adjointness for the weights `α!`.
    refine mul_left_cancel₀ (cast_ne_zero.2 (∑ i, α i).factorial_ne_zero) ?_
    calc ((∑ i, α i)! : O) * ((linSubst A (monomial β 1)).coeff α * η α)
        = (∏ i, (α i)! : ℕ) * (linSubst A (monomial β 1)).coeff α * (multinomial univ α * η α) := by
          rw [← multinomial_spec univ α, cast_mul]; ring
      _ = (∏ i, (β i)! : ℕ) * (linSubst Aᵀ (monomial α 1)).coeff β *
            (multinomial univ β * η β) := by
          rw [prod_factorial_mul_coeff_linSubst, ← hη α, ← hη β, h_deg]
      _ = (∑ i, α i)! * (η β * (linSubst Aᵀ (monomial α 1)).coeff β) := by
          rw [h_deg, ← multinomial_spec univ β, cast_mul]; ring
  · -- In different degrees both coefficients vanish.
    simp [coeff_linSubst_monomial_eq_zero, h_deg, Ne.symm h_deg]

end SchurModule.Average

end
