module

public import Lib.General.NumberTheory.FinitePlaces
public import Lib.General.NumberTheory.PadicLimitsValuation
public import New.ProductFormula.PrimePadicIso

/-!
# The height of a family over all places

A height for families of complex numbers indexed by the pairs `ι` of a prime `p` and an isomorphism
`ℂ ≃+* ℚ̄_p` (`New.PrimePadicIso`).

* `New.HeightLe c y`: for some multiplier `H ≠ 0` and some `h p ≥ 0`, the conjugates of `H` are
  bounded by `exp α`, the numbers `H * y ι` are bounded `p`-adically by `p ^ h p`, and
  `α + ∑ h p * log p ≤ c` over every finite set of primes.
* `New.HeightLe.of_mul_le`, `New.HeightLe.of_le`, `New.HeightLe.mono`, `New.HeightLe.mul`,
  `New.HeightLe.prod`, `New.HeightLe.pow`: the calculus of heights.

## Relation to the literature

The multiplier H, and so the bound at infinity, does not depend on ι, while y ι may; so each prime
may use its own twist. Related work: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps
global, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006.
-/

@[expose] public section

open Algebra Module Real Finset Filter IntermediateField AdjoinSimple Padic PadicAlgCl

namespace New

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

end HeightLe

end New
