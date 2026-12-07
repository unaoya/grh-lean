module

public import NumberTheory.ProductFormula.PrimePadicIso
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation
public import NumberTheory.NumberFields.General.NumberTheory.FinitePlaces

/-!
# Product formulas for local norm bounds

Use the rational product formula and the norm of an algebraic number to assemble archimedean
and nonarchimedean bounds over a finite set of primes.

## Relation to the literature

Source: the number-field formulas `NumberField.prod_abs_eq_one` and
`NumberField.FinitePlace.prod_eq_inv_abs_norm` in Mathlib. The rational logarithmic
formula below uses `Nat.prod_pow_prime_padicValNat` to express the finite sum.
-/

open MatrixAlgebra NumberFields

@[expose] public section


open Algebra Module Real Finset Filter IntermediateField AdjoinSimple Padic PadicAlgCl

namespace ProductFormula

/-- The product formula for `ℚ`, in logarithms: `log |q| + ∑ log |q|_p = 0` (`log q` is `log |q|`
and `log 0 = 0`), the sum taken over the primes below any bound `M` that exceeds the absolute value
of the numerator of `q` and the denominator of `q`. -/
lemma log_product_formula {M : ℕ} {q : ℚ} (h_num_lt : q.num.natAbs < M) (h_den_lt : q.den < M) :
    log q + ∑ p ∈ range M with p.Prime, log (padicNorm p q) = 0 := by
  -- Factor the numerator and the denominator into primes and take logarithms; the term of `p`
  -- in `log |q|` is `v_p(q) * log p`, which cancels `log |q|_p = -v_p(q) * log p`.
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have log_nat {n : ℕ} (hn : n ≠ 0) (hnM : n < M) :
      log n = ∑ p ∈ range M with p.Prime, padicValNat p n * log p := by
    conv_lhs => rw [← Nat.prod_pow_prime_padicValNat n hn M hnM]
    simp +contextual [log_prod, Nat.Prime.ne_zero]
  have log_q : log q = log q.num.natAbs - log q.den := by simp [q.cast_def, log_div, hq]
  have log_norm (p : ℕ) :
      log (padicNorm p q) = (padicValNat p q.den - padicValNat p q.num.natAbs) * log p := by
    simp [padicNorm.eq_zpow_of_nonzero hq, padicValRat, padicValInt]
  rw [log_q, log_nat (by simpa using hq) h_num_lt, log_nat q.den_nz h_den_lt]
  simp [log_norm, sub_mul]

/-- Summed over a finite set `T` of primes `p` with weights `log p`, the `p`-adic valuations of a
natural number `a` are at most `log b` for every natural number `b ≥ a`.

Formerly `Selmer.sum_padicValNat_mul_log_le`, it bounded the prime contributions to the
Selmer estimates. -/
lemma sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ p ∈ T, (padicValNat p a : ℝ) * log p ≤ log b :=
  calc ∑ p ∈ T, (padicValNat p a : ℝ) * log p = ∑ p ∈ T, a.factorization p * log p :=
      sum_congr rfl fun p hp ↦ by rw [a.factorization_def (hT p hp)]
    _ ≤ ∑ p ∈ T ∪ a.factorization.support, a.factorization p * log p := by
      grw [← T.subset_union_left]
    _ = log a := by
      rw [log_nat_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ subset_union_right _ (by simp)]
    _ ≤ log b := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [a.cast_nonneg (α := ℝ)]) (Nat.cast_le.2 hab)

/-- Let `H` be an algebraic number of degree `n` and `F` an algebraically closed normed field of
characteristic zero with the cardinality of `ℂ`. If `‖ι H‖ ≤ exp b` for all isomorphisms
`ι : ℂ ≃+* F`, then the norm of `H` from `ℚ(H)` to `ℚ` has size at most `exp (n * b)` in `F`. -/
private lemma norm_algebraMap_norm_gen_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
    (hF : Cardinal.mk ℂ = Cardinal.mk F) {H : ℂ} (h_alg : IsAlgebraic ℚ H) {b : ℝ}
    (hb : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp b) :
    ‖algebraMap ℚ F (Algebra.norm ℚ (AdjoinSimple.gen ℚ H))‖ ≤ exp (finrank ℚ ℚ⟮H⟯ * b) := by
  have : NumberField ℚ⟮H⟯ := { to_finiteDimensional := adjoin.finiteDimensional h_alg.isIntegral }
  -- Each conjugate of `H` in `F` is `ι H` for some isomorphism `ι`.
  have conj_le (σ : ℚ⟮H⟯ →ₐ[ℚ] F) : ‖σ (gen ℚ H)‖ ≤ exp b := by
    obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* F, ∀ a : ℚ⟮H⟯, ι a = σ a :=
      exists_ringEquiv_extend hF ℚ⟮H⟯.val.toRingHom σ Subtype.val_injective σ.injective
    simpa [← hι] using hb ι
  calc _ = ∏ σ : ℚ⟮H⟯ →ₐ[ℚ] F, ‖σ (gen ℚ H)‖ := by rw [norm_eq_prod_embeddings, norm_prod]
    _ ≤ ∏ _σ : ℚ⟮H⟯ →ₐ[ℚ] F, exp b := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦ conj_le σ
    _ = exp (finrank ℚ ℚ⟮H⟯ * b) := by simp [exp_nat_mul]

/-- The product formula gives a nonnegative bound for the sum of the logarithmic norm bounds
of a nonzero complex number. The finite sum must include the given set `S` of primes. -/
lemma nonneg_of_norm_le_of_sum_mul_log_le {c : ℝ} {H : ℂ} {α : ℝ} {β : ℕ → ℝ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (hβ : ∀ ι : PrimePadicIso, ‖ι.iso H‖ ≤ ((ι.prime : ℕ) : ℝ) ^ β ι.prime)
    (h_sum : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → S ⊆ T →
      α + ∑ p ∈ T, β p * log p ≤ c) : 0 ≤ c := by
  have h_padic (p : ℕ) [hp : Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) :
      ‖ι H‖ ≤ exp (β p * log p) := by
    simpa [rpow_def_of_pos, hp.out.pos, mul_comm] using hβ ⟨⟨p, hp.out⟩, ι⟩
  -- `H` is algebraic, because its `2`-adic size is bounded uniformly in `ι`.
  have h_alg : IsAlgebraic ℚ H := isAlgebraic_of_norm_complexToCp_le (by simpa using h_padic 2)
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional h_alg.isIntegral
  let q : ℚ := Algebra.norm ℚ (gen ℚ H)
  let n : ℕ := finrank ℚ ℚ⟮H⟯
  have hq : q ≠ 0 := norm_ne_zero_iff.2 (by simpa [Subtype.ext_iff] using hH)
  have h_inf : log q ≤ n * α := by
    rw [← log_abs, log_le_iff_le_exp (by simpa using hq)]
    simpa using norm_algebraMap_norm_gen_le rfl h_alg hα
  have h_fin (p : ℕ) (hp : p.Prime) : log (padicNorm p q) ≤ n * (β p * log p) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← Padic.eq_padicNorm, log_le_iff_le_exp (norm_pos_iff.2 (Rat.cast_ne_zero.2 hq)),
      ← PadicAlgCl.norm_extends]
    exact norm_algebraMap_norm_gen_le mk_complex_eq_mk_padicAlgCl h_alg (h_padic p)
  -- Sum over the primes below a number `N` that exceeds the numerator and the denominator.
  let N : ℕ := q.num.natAbs + q.den + 1 + S.sup id
  have hST : S ⊆ (range N).filter Nat.Prime := by
    intro p hp
    have h_sup : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact mem_filter.2 ⟨mem_range.2 (by dsimp [N]; omega), hS p hp⟩
  refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.2 (finrank_pos : 0 < n))
  calc 0 = log q + ∑ p ∈ range N with p.Prime, log (padicNorm p q) :=
      (log_product_formula (by omega) (by omega)).symm
    _ ≤ n * α + ∑ p ∈ range N with p.Prime, n * (β p * log p) :=
      add_le_add h_inf (sum_le_sum fun p hp ↦ h_fin p (mem_filter.1 hp).2)
    _ = n * (α + ∑ p ∈ range N with p.Prime, β p * log p) := by rw [mul_add, mul_sum]
    _ ≤ n * c := mul_le_mul_of_nonneg_left (h_sum _ (fun p hp ↦ (mem_filter.1 hp).2) hST) n.cast_nonneg


end ProductFormula
