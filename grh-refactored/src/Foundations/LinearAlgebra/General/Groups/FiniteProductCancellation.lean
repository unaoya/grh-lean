module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Cancellation and norm bounds for finite products

A unit scalar and the reciprocals of one family cancel in a squared product.
Under a field embedding, the bounds in the exponent add over the two families.

## Relation to the literature

Source: known. These identities use the finite-product multiplication law and
the multiplicativity of the norm.
-/

@[expose] public section

namespace Finset

/-- If the product of the pairs `a χ * b χ` is `v ^ |G|`, every `ψ` factors as `φ * χ`
with `m v ≤ m (a φ * b χ)` for a multiplicative map `m` into an ordered monoid with zero.
This generalises `AdmissibleData.exists_mul_eq_norm_map_le_norm_map_mul`. -/
lemma exists_mul_eq_le_map_mul_of_pow_eq_prod {G K M : Type*} [Group G] [Fintype G]
    [CommMonoid K] [LinearOrderedCommMonoidWithZero M] (m : K →* M) {a b : G → K} {v : K}
    (hv : v ^ Fintype.card G = ∏ χ : G, a χ * b χ) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ m v ≤ m (a φ * b χ) := by
  -- The map `χ ↦ ψ / χ` permutes the first factors, so one product is at least the geometric mean.
  obtain ⟨χ, -, h_max⟩ := exists_max_image univ (fun χ ↦ m (a (ψ / χ) * b χ)) univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel ..,
    le_of_pow_le_pow_left₀ (n := Fintype.card G) Fintype.card_ne_zero zero_le ?_⟩
  have h_perm : ∏ x : G, m (a (ψ / x)) = ∏ x : G, m (a x) :=
    (Equiv.divLeft ψ).prod_comp (m ∘ a)
  calc
    m v ^ Fintype.card G = ∏ χ, m (a (ψ / χ) * b χ) := by
      simp only [← map_pow, hv, map_prod, map_mul, prod_mul_distrib, h_perm]
    _ ≤ ∏ _ : G, m (a (ψ / χ) * b χ) := prod_le_prod h_max
    _ = m (a (ψ / χ) * b χ) ^ Fintype.card G := prod_const _

/-- Cancel the nonzero scalar and the factors in the second family against
their inverses, and combine corresponding factors in the first family. -/
lemma inv_mul_prod_inv_sq_cancel {I J K : Type*} [CommGroupWithZero K]
    (s : Finset I) (t : Finset J) {q : K} (G A C : I → K) (B : J → K)
    (hq : q ≠ 0) (hB : ∀ j ∈ t, B j ≠ 0) (hA : ∀ i ∈ s, G i * A i = C i) :
    (q⁻¹ * ((∏ i ∈ s, G i) * ∏ j ∈ t, (B j)⁻¹) ^ 2) *
        (q * ((∏ i ∈ s, A i) * ∏ j ∈ t, B j) ^ 2) =
      (∏ i ∈ s, C i) ^ 2 := by
  have h_prod : (∏ j ∈ t, B j) ≠ 0 := prod_ne_zero_iff.2 hB
  rw [prod_inv_distrib]
  have h_pair :
      ((∏ i ∈ s, G i) * (∏ j ∈ t, B j)⁻¹) *
        ((∏ i ∈ s, A i) * ∏ j ∈ t, B j) = ∏ i ∈ s, C i := by
    calc
      _ = ((∏ i ∈ s, G i) * ∏ i ∈ s, A i) *
          ((∏ j ∈ t, B j)⁻¹ * ∏ j ∈ t, B j) := by ac_rfl
      _ = _ := by
        rw [inv_mul_cancel₀ h_prod, mul_one, ← prod_mul_distrib]
        exact prod_congr rfl hA
  calc
    _ = (q⁻¹ * q) * (((∏ i ∈ s, G i) * (∏ j ∈ t, B j)⁻¹) *
        ((∏ i ∈ s, A i) * ∏ j ∈ t, B j)) ^ 2 := by
      simp only [mul_pow]
      ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hq, one_mul, h_pair]

/-- A scalar whose inverse has norm at most one contributes no positive cost.
The logarithmic bounds for the other factors sum, and squaring doubles the sum. -/
lemma norm_map_inv_mul_prod_inv_sq_le {I J K F H : Type*} [Field K] [NormedField F]
    [FunLike H K F] [RingHomClass H K F] (σ : H) (s : Finset I) (t : Finset J) (q : K)
    (G : I → K) (B : J → K) {a : I → ℝ} {b : J → ℝ}
    (hq : ‖σ q⁻¹‖ ≤ 1) (hG : ∀ i ∈ s, ‖σ (G i)‖ ≤ Real.exp (a i))
    (hB : ∀ j ∈ t, ‖σ (B j)⁻¹‖ ≤ Real.exp (b j)) :
    ‖σ (q⁻¹ * ((∏ i ∈ s, G i) * ∏ j ∈ t, (B j)⁻¹) ^ 2)‖ ≤
      Real.exp (2 * ((∑ i ∈ s, a i) + ∑ j ∈ t, b j)) := by
  have hs : ‖σ (∏ i ∈ s, G i)‖ ≤ Real.exp (∑ i ∈ s, a i) := by
    rw [map_prod, norm_prod, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hG
  have ht : ‖σ (∏ j ∈ t, (B j)⁻¹)‖ ≤ Real.exp (∑ j ∈ t, b j) := by
    rw [map_prod, norm_prod, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hB
  rw [map_mul, norm_mul, map_pow, norm_pow, map_mul, norm_mul]
  calc
    _ ≤ 1 * (Real.exp (∑ i ∈ s, a i) * Real.exp (∑ j ∈ t, b j)) ^ 2 := by gcongr
    _ = _ := by rw [one_mul, ← Real.exp_add, ← Real.exp_nat_mul]; norm_num

/-- The inverse power cancels the power of `q`, and corresponding factors
in the two finite products multiply to `B i`. -/
lemma inv_pow_mul_prod_mul_pow_mul_prod_eq {I K : Type*} [CommGroupWithZero K]
    (s : Finset I) (q C : K) (d : ℕ) (R A B : I → K) (hq : q ^ d ≠ 0)
    (h_pair : ∀ i ∈ s, R i * A i = B i) :
    (q⁻¹ ^ d * ∏ i ∈ s, R i) * ((C * q) ^ d * ∏ i ∈ s, A i) =
      C ^ d * ∏ i ∈ s, B i := by
  rw [inv_pow, mul_pow]
  calc
    _ = ((q ^ d)⁻¹ * q ^ d) * C ^ d * ((∏ i ∈ s, R i) * ∏ i ∈ s, A i) := by ac_rfl
    _ = _ := by
      rw [inv_mul_cancel₀ hq, one_mul, ← prod_mul_distrib]
      exact congrArg (C ^ d * ·) (prod_congr rfl h_pair)

/-- When the remaining factors `C` and `B` are shared, the same cancellation
gives equal products at any two parameters. -/
lemma inv_pow_mul_prod_mul_eq_of_factorization {I T K : Type*} [CommGroupWithZero K]
    (s : Finset I) (C : K) (d : ℕ) (q V : T → K) (R A : T → I → K) (B : I → K)
    (hV : ∀ t, V t = (C * q t) ^ d * ∏ i ∈ s, A t i)
    (h_ne : ∀ t, V t ≠ 0) (h_pair : ∀ t i, i ∈ s → R t i * A t i = B i) (t t₀ : T) :
    ((q t)⁻¹ ^ d * ∏ i ∈ s, R t i) * V t =
      ((q t₀)⁻¹ ^ d * ∏ i ∈ s, R t₀ i) * V t₀ := by
  have h_eval (u : T) : ((q u)⁻¹ ^ d * ∏ i ∈ s, R u i) * V u = C ^ d * ∏ i ∈ s, B i := by
    have hq : (q u) ^ d ≠ 0 := fun h_zero ↦ h_ne u (by rw [hV u, mul_pow, h_zero, mul_zero, zero_mul])
    rw [hV u]
    exact inv_pow_mul_prod_mul_pow_mul_prod_eq s (q u) C d (R u) (A u) B hq (h_pair u)
  exact (h_eval t).trans (h_eval t₀).symm

/-- The logarithmic bound of an inverse power times a finite product is the
bound for the inverse multiplied by its exponent, plus the bounds of the factors. -/
lemma norm_map_inv_pow_mul_prod_le {I K F H : Type*} [Field K] [NormedField F]
    [FunLike H K F] [RingHomClass H K F] (σ : H) (s : Finset I) (q : K) (d : ℕ)
    (R : I → K) {b : ℝ} {a : I → ℝ} (hq : ‖σ q⁻¹‖ ≤ Real.exp b)
    (h_factor : ∀ i ∈ s, ‖σ (R i)‖ ≤ Real.exp (a i)) :
    ‖σ (q⁻¹ ^ d * ∏ i ∈ s, R i)‖ ≤ Real.exp (d * b + ∑ i ∈ s, a i) := by
  have h_prod : ‖σ (∏ i ∈ s, R i)‖ ≤ ∏ i ∈ s, Real.exp (a i) := by
    rw [map_prod, norm_prod]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_factor
  rw [map_mul, norm_mul, map_pow, norm_pow]
  calc
    _ ≤ Real.exp b ^ d * ∏ i ∈ s, Real.exp (a i) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]

end Finset
