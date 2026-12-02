module

public import Lib.General.NumberTheory.FinitePlaces
public import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# The height of a family over all places: products, monotonicity and the product formula

A height for families of complex numbers indexed by the pairs `ι` of a prime `p` and an isomorphism
`ℂ ≃+* ℚ̄_p` (`New.PrimePadicIso`).

* `New.HeightLe c y`: for some multiplier `H ≠ 0` and some `h p ≥ 0`, the conjugates of `H` are
  bounded by `exp α`, the numbers `H * y ι` are bounded `p`-adically by `p ^ h p`, and
  `α + ∑ h p * log p ≤ c` over every finite set of primes.
* `New.HeightLe.of_mul_le`, `New.HeightLe.of_le`, `New.HeightLe.mono`, `New.HeightLe.mul`,
  `New.HeightLe.prod`, `New.HeightLe.pow`: the calculus of heights.
* `New.HeightLe.nonneg_of_one`: the constant family `1` has height at least `0`, by the product
  formula (`New.log_product_formula`) for the norm of `H`. `New.HeightLe.neg_le_of_norm_map_le` is
  the form for a number `z ≠ 0`.

## Relation to the literature

The multiplier H, and so the bound at infinity, does not depend on ι, while y ι may; so each prime
may use its own twist. Related work: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps
global, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006.
-/

@[expose] public section

open Algebra Module Real Finset Filter IntermediateField AdjoinSimple Padic PadicAlgCl

namespace New

/-- A prime `p` together with an isomorphism of `ℂ` with the algebraic closure `ℚ̄_p` of `ℚ_p`. -/
structure PrimePadicIso : Type where
  /-- The prime `p`. -/
  prime : Nat.Primes
  /-- The isomorphism `ℂ ≃+* ℚ̄_p`. -/
  iso : ℂ ≃+* PadicAlgCl prime

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- The family `y`, with one complex number for each pair `ι` of a prime `p` and an isomorphism
`ℂ ≃+* ℚ̄_p`, has height at most `c`: there are a multiplier `H ≠ 0` and real numbers `h_∞ = α` and
`h_p = h p ≥ 0` with the three properties below. -/
def HeightLe (c : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∃ (H : ℂ) (α : ℝ) (h : ℕ → ℝ), H ≠ 0 ∧ (∀ p : ℕ, 0 ≤ h p) ∧
    -- `log |σ H| ≤ h_∞` for all `σ`
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α) ∧
    -- `v_ι(H y_ι) ≥ -h_p` for all `ι`, with `p = ι.prime`
    (∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ h ι.prime) ∧
    -- `h_∞ + ∑ h_p log p ≤ c`, for the sum over every finite set of primes
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → α + ∑ p ∈ T, h p * log p ≤ c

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

namespace HeightLe

/-! ### The calculus of heights -/

/-- Let `y`, `y'` be families of complex numbers indexed by the pairs `ι` of a prime `p` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_p`. If `y` has height at most `c ≤ c'`, and `y' ι` is `p`-adically no
larger than `y ι` under each `ι.iso`, then `y'` has height at most `c'`. -/
lemma mono (hy : HeightLe c y) (hc : c ≤ c')
    (h_le : ∀ ι : PrimePadicIso, ‖ι.iso (y' ι)‖ ≤ ‖ι.iso (y ι)‖) : HeightLe c' y' := by
  obtain ⟨H, α, e, hH, he_nonneg, hα, he, h_sum⟩ := hy
  refine ⟨H, α, e, hH, he_nonneg, hα, fun ι ↦ ?_, fun T hT ↦ (h_sum T hT).trans hc⟩
  calc ‖ι.iso (H * y' ι)‖ ≤ ‖ι.iso (H * y ι)‖ := by
        simpa only [map_mul, norm_mul] using mul_le_mul_of_nonneg_left (h_le ι) (norm_nonneg _)
    _ ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime := he ι

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `p` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_p`, of height at most `c ≤ c'`. Multiplying `y ι` by a rational power
`N ι ^ e ι` of a natural number `N ι` prime to `p` gives a family of height at most `c'`. -/
lemma rpow_mul (hy : HeightLe c y) (hc : c ≤ c') {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    HeightLe c' fun ι : PrimePadicIso ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * y ι := by
  -- The positive integral power `(N ι ^ e ι) ^ (e ι).den` is an integral power of `N ι`, which is
  -- a unit at the prime of `ι`; so `N ι ^ e ι` has norm `1` under `ι.iso`.
  refine hy.mono hc fun ι ↦ ?_
  have h_exp : (e ι : ℝ) * (e ι).den = (e ι).num := mod_cast (e ι).mul_den_eq_num
  have h_pow : (((N ι : ℝ) ^ (e ι : ℝ) : ℝ) : ℂ) ^ (e ι).den = (N ι : ℂ) ^ (e ι).num := by
    simp [← Complex.ofReal_pow, ← rpow_mul_natCast, h_exp]
  have h_unit : ‖ι.iso ((N ι : ℝ) ^ (e ι : ℝ) : ℝ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (e ι).den_nz, ← norm_pow, ← map_pow, h_pow]
    simp [(hN ι).norm_natCast_eq_one]
  rw [map_mul, norm_mul, h_unit, one_mul]

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `p` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_p`. Suppose `H ≠ 0` has `|σ H| ≤ exp α` for all automorphisms `σ` of
`ℂ`, `H * y ι` has `p`-adic norm at most `exp (e p)` under each `ι.iso`, and `α + ∑ e p ≤ c` for the
sum over every finite set of primes. Then `y` has height at most `c`. The `e p` may have any
sign. -/
lemma of_mul_le {H : ℂ} {α : ℝ} {e : ℕ → ℝ} (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e ι.prime))
    (h_sum : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → α + ∑ p ∈ T, e p ≤ c) : HeightLe c y := by
  -- Take `h_p = (e p)₊ / log p`. The sum of `(e p)₊` over `T` is that of `e p` over a part of `T`.
  have h_cancel {p : ℕ} (hp : p.Prime) : (e p)⁺ / log p * log p = (e p)⁺ := by simp [hp.log_pos.ne']
  refine ⟨H, α, fun p ↦ (e p)⁺ / log p, hH, fun p ↦ by positivity, hα, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_comm (log _), h_cancel ι.prime.prop]
    exact (he ι).trans (exp_le_exp.2 (le_posPart _))
  · calc α + ∑ p ∈ T, (e p)⁺ / log p * log p = α + ∑ p ∈ T with 0 ≤ e p, e p := by
          rw [sum_filter, sum_congr rfl fun p hp ↦ h_cancel (hT p hp)]
          simp only [posPart_def, max_def'] -- `(e p)⁺` is `e p` if `0 ≤ e p`, and else `0`
      _ ≤ c := h_sum _ fun p hp ↦ hT p (mem_filter.1 hp).1

/-- If reals `e p` have sum at most `c` over every finite set of primes, and `y ι` has `p`-adic norm
at most `exp (e p)` under `ι.iso` for every pair `ι` of a prime `p = ι.prime` and an isomorphism
`ι.iso : ℂ ≃+* ℚ̄_p`, then the family `y` has height at most `c`: some `H ≠ 0`, `α` and `h p ≥ 0`
satisfy `|σ H| ≤ exp α` for all automorphisms `σ` of `ℂ`, `‖ι.iso (H * y ι)‖ ≤ p ^ h p` for all `ι`,
and `α + ∑ h p * log p ≤ c` over finite sets of primes. -/
lemma of_le {e : ℕ → ℝ} (h_sum : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → ∑ p ∈ T, e p ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe c y :=
  of_mul_le (α := 0) one_ne_zero (by simp) (by simpa using h_norm) (by simpa using h_sum)

/-- If `H ≠ 0` and `|σ H| ≤ exp c` for all automorphisms `σ` of `ℂ`, then the constant family `H⁻¹`,
indexed by the pairs `ι` of a prime `p` and an isomorphism `ι.iso : ℂ ≃+* ℚ̄_p`, has height at most
`c`: some `H' ≠ 0`, `α` and `h p ≥ 0` satisfy `|σ H'| ≤ exp α` for all `σ`,
`‖ι.iso (H' * H⁻¹)‖ ≤ p ^ h p` for all `ι`, and `α + ∑ h p * log p ≤ c` over finite sets of
primes. -/
lemma inv_const {H : ℂ} (hH : H ≠ 0) (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp c) :
    HeightLe c fun _ : PrimePadicIso ↦ H⁻¹ :=
  of_mul_le (e := 0) hH h_conj (by simp [hH]) (by simp)

/-- Let `y`, `y'` be families of complex numbers indexed by the pairs `ι` of a prime `p` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_p`, of height at most `c` and `c'`; then the pointwise product
`y * y'` has height at most `c + c'`. -/
lemma mul (hy : HeightLe c y) (hy' : HeightLe c' y') : HeightLe (c + c') (y * y') := by
  obtain ⟨H, α, e, hH, he_nonneg, hα, he, h_sum⟩ := hy
  obtain ⟨H', α', e', hH', he_nonneg', hα', he', h_sum'⟩ := hy'
  -- Multiply the two multipliers and add the exponents at every place.
  refine ⟨H * H', α + α', e + e', mul_ne_zero hH hH',
    fun p ↦ add_nonneg (he_nonneg p) (he_nonneg' p), fun σ ↦ ?_, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · simpa [exp_add] using mul_le_mul (hα σ) (hα' σ) (norm_nonneg _) (exp_nonneg _)
  · calc ‖ι.iso (H * H' * (y * y') ι)‖ = ‖ι.iso (H * y ι)‖ * ‖ι.iso (H' * y' ι)‖ := by
          rw [Pi.mul_apply, mul_mul_mul_comm, map_mul, norm_mul]
      _ ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime * ((ι.prime : ℕ) : ℝ) ^ e' ι.prime :=
        mul_le_mul (he ι) (he' ι) (norm_nonneg _) (by positivity)
      _ = ((ι.prime : ℕ) : ℝ) ^ (e + e') ι.prime := (rpow_add (mod_cast ι.prime.prop.pos) _ _).symm
  · simp only [Pi.add_apply, add_mul, sum_add_distrib]
    linarith [h_sum T hT, h_sum' T hT]

/-- Heights add in finite products: if each `y i`, a family indexed by the pairs `ι` of a prime `p`
and an isomorphism `ι.iso : ℂ ≃+* ℚ̄_p`, has height at most `c i`, then the pointwise product of the
`y i` has height at most the sum of the `c i`. -/
lemma prod {κ : Type*} {s : Finset κ} {c : κ → ℝ} {y : κ → PrimePadicIso → ℂ}
    (hy : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by
  induction s using cons_induction with
  | empty => exact of_le (e := 0) (by simp) (by simp)
  | cons i s hi ih =>
    simpa using (hy i (mem_cons_self i s)).mul (ih fun j hj ↦ hy j (mem_cons_of_mem hj))

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `p` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_p`, of height at most `c`; then its pointwise power `y ^ n` has height
at most `n * c`. -/
lemma pow (hy : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  simpa using prod (s := range n) fun _ _ ↦ hy

/-- Let `H` be an algebraic number of degree `n` and `F` an algebraically closed normed field of
characteristic zero with the cardinality of `ℂ`. If `‖ι H‖ ≤ exp b` for all isomorphisms
`ι : ℂ ≃+* F`, then the norm of `H` from `ℚ(H)` to `ℚ` has size at most `exp (n * b)` in `F`. -/
lemma norm_algebraMap_norm_gen_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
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
lemma nonneg_of_norm_le_of_sum_mul_log_le {H : ℂ} {α : ℝ} {e : ℕ → ℝ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso H‖ ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (h_sum : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → S ⊆ T →
      α + ∑ p ∈ T, e p * log p ≤ c) : 0 ≤ c := by
  have h_padic (p : ℕ) [hp : Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) :
      ‖ι H‖ ≤ exp (e p * log p) := by
    simpa [rpow_def_of_pos, hp.out.pos, mul_comm] using he ⟨⟨p, hp.out⟩, ι⟩
  -- `H` is algebraic, because its `2`-adic size is bounded uniformly in `ι`.
  have h_alg : IsAlgebraic ℚ H := isAlgebraic_of_norm_complexToCp_le (by simpa using h_padic 2)
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional h_alg.isIntegral
  let q : ℚ := Algebra.norm ℚ (gen ℚ H)
  let n : ℕ := finrank ℚ ℚ⟮H⟯
  have hq : q ≠ 0 := norm_ne_zero_iff.2 (by simpa [Subtype.ext_iff] using hH)
  have h_inf : log q ≤ n * α := by
    rw [← log_abs, log_le_iff_le_exp (by simpa using hq)]
    simpa using norm_algebraMap_norm_gen_le rfl h_alg hα
  have h_fin (p : ℕ) (hp : p.Prime) : log (padicNorm p q) ≤ n * (e p * log p) := by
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
    _ ≤ n * α + ∑ p ∈ range N with p.Prime, n * (e p * log p) :=
      add_le_add h_inf (sum_le_sum fun p hp ↦ h_fin p (mem_filter.1 hp).2)
    _ = n * (α + ∑ p ∈ range N with p.Prime, e p * log p) := by rw [mul_add, mul_sum]
    _ ≤ n * c := mul_le_mul_of_nonneg_left (h_sum _ (fun p hp ↦ (mem_filter.1 hp).2) hST) n.cast_nonneg

/-- If the constant family `1` has height at most `c`, then `0 ≤ c`. -/
lemma nonneg_of_one (h_one : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨H, α, e, hH, -, hα, he, h_sum⟩ := h_one
  exact nonneg_of_norm_le_of_sum_mul_log_le ∅ (by simp) hH hα
    (by simpa using he) (fun T hT _ ↦ h_sum T hT)

/-- A consequence of the product formula: if `z ≠ 0`, the constant family `z` has height at most
`c`, and `|σ z| ≤ exp c'` for all automorphisms `σ` of `ℂ`, then `-c ≤ c'`. -/
lemma neg_le_of_norm_map_le {z : ℂ} (h_height : HeightLe c fun _ : PrimePadicIso ↦ z) (hz : z ≠ 0)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp c') : -c ≤ c' := by
  -- The product of the constant families `z⁻¹` and `z` is the constant family `1`.
  have h_one : HeightLe (c' + c) 1 := by
    simpa [Pi.mul_def, Pi.one_def, hz] using (inv_const hz h_conj).mul h_height
  linarith [h_one.nonneg_of_one]

/-- If `x_ι y_ι = z ≠ 0`, the loss from `y` is bounded by its height, and the signed logarithmic
norm bounds of `x` can be summed over finite sets containing `S`. -/
lemma neg_le_of_norm_map_le_mul_of_local_norm_le {z : ℂ} {x : PrimePadicIso → ℂ} {b : ℝ}
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hz : z ≠ 0) (hy : HeightLe c y)
    (h_mul : ∀ ι : PrimePadicIso, x ι * y ι = z)
    (h_local : ∀ ι : PrimePadicIso, ‖ι.iso (x ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (h_signed : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → S ⊆ T →
      ∑ p ∈ T, e p * log p ≤ b)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp c') : -(c + b) ≤ c' := by
  obtain ⟨H, α, f, hH, -, hα, h_norm, h_sum⟩ := hy
  have h_nonneg : 0 ≤ (c' + c) + b := by
    refine nonneg_of_norm_le_of_sum_mul_log_le (c := (c' + c) + b)
      (α := α + c') (e := f + e) S hS (mul_ne_zero hH hz) ?_ ?_ ?_
    · intro σ
      rw [map_mul, norm_mul, exp_add]
      exact mul_le_mul (hα σ) (h_conj σ) (norm_nonneg _) (exp_nonneg _)
    · intro ι
      calc
        ‖ι.iso (H * z)‖ = ‖ι.iso (H * y ι)‖ * ‖ι.iso (x ι)‖ := by
          rw [← h_mul ι]
          simp only [map_mul, norm_mul]
          ac_rfl
        _ ≤ _ := by
          rw [Pi.add_apply, rpow_add (mod_cast ι.prime.prop.pos)]
          exact mul_le_mul (h_norm ι) (h_local ι) (norm_nonneg _) (by positivity)
    · intro T hT hST
      simp only [Pi.add_apply, add_mul, sum_add_distrib]
      linarith [h_signed T hT hST, h_sum T hT]
  linarith

end HeightLe

end New
