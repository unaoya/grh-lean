module

public import Foundations.LinearAlgebra.Base

/-! # Squared norms proportional up to a common modulus power -/

open MatrixAlgebra

@[expose] public section


namespace ClassField

open Finset

variable {I : Type*} {q : I → ℕ} {c c' : I → ℂ} {f f' : I → ℝ}

/-- The squared norm of `c i` is proportional to `q i ^ k * f i ^ 2` with the same real
factor for all `i`. The factor may be zero. -/
def HasAbsUpToNormPower (q : I → ℕ) (c : I → ℂ) (f : I → ℝ) (k : ℤ) : Prop :=
  ∃ C : ℝ, ∀ i : I, ‖c i‖ ^ 2 = C * (q i : ℝ) ^ k * f i ^ 2

/-- Proportional squared norms for some common integer modulus exponent. -/
abbrev HasAbsUpToSomeNormPower (q : I → ℕ) (c : I → ℂ) (f : I → ℝ) : Prop :=
  ∃ k : ℤ, HasAbsUpToNormPower q c f k

/-- Multiplying two laws adds their exponents and multiplies their real factors. -/
lemma HasAbsUpToSomeNormPower.mul (hq : ∀ i, q i ≠ 0)
    (hc : HasAbsUpToSomeNormPower q c f) (hc' : HasAbsUpToSomeNormPower q c' f') :
    HasAbsUpToSomeNormPower q (c * c') (f * f') := by
  obtain ⟨k, C, h⟩ := hc
  obtain ⟨k', C', h'⟩ := hc'
  refine ⟨k + k', C * C', fun i ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow, h, h',
    zpow_add₀ (Nat.cast_ne_zero.2 (hq i))]
  ring

lemma HasAbsUpToSomeNormPower.one (q : I → ℕ) : HasAbsUpToSomeNormPower q 1 1 :=
  ⟨0, 1, by simp⟩

lemma HasAbsUpToSomeNormPower.const (q : I → ℕ) (a : ℂ) :
    HasAbsUpToSomeNormPower q (fun _ ↦ a) 1 :=
  ⟨0, ‖a‖ ^ 2, by simp⟩

/-- Taking reciprocals negates the exponent and inverts the real factor. -/
lemma HasAbsUpToSomeNormPower.inv (h : HasAbsUpToSomeNormPower q c f) :
    HasAbsUpToSomeNormPower q c⁻¹ f⁻¹ := by
  obtain ⟨k, C, hc⟩ := h
  exact ⟨-k, C⁻¹, fun i ↦ by simp [hc, zpow_neg, mul_comm]⟩

/-- Finite products preserve proportionality up to an integer power of a nonzero modulus. -/
lemma HasAbsUpToSomeNormPower.prod {A : Type*} {s : Finset A} {γ : A → I → ℂ} {F : A → I → ℝ}
    (hq : ∀ i, q i ≠ 0) (h : ∀ a ∈ s, HasAbsUpToSomeNormPower q (γ a) (F a)) :
    HasAbsUpToSomeNormPower q (∏ a ∈ s, γ a) (∏ a ∈ s, F a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasAbsUpToSomeNormPower.one q
  | cons a s ha ih =>
    simpa only [prod_cons] using
      HasAbsUpToSomeNormPower.mul hq (h a (mem_cons_self a s))
        (ih fun b hb ↦ h b (mem_cons_of_mem hb))

/-- Dividing by the nonzero value at an index with modulus and reference value one cancels the
real factor and yields the square root of the modulus power. -/
lemma HasAbsUpToNormPower.norm_div_eq {k : ℤ} (h : HasAbsUpToNormPower q c f k) {base : I}
    (hq : q base = 1) (hf_base : f base = 1) (hf : ∀ i, 0 ≤ f i) (hc : c base ≠ 0) (i : I) :
    ‖c i / c base‖ = (q i : ℝ) ^ (k / 2 : ℝ) * f i := by
  obtain ⟨C, h_norm⟩ := h
  have hC : ‖c base‖ ^ 2 = C := by simp [h_norm, hq, hf_base]
  have h_sq : ((q i : ℝ) ^ (k / 2 : ℝ)) ^ 2 = (q i : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_intCast]
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (by positivity) (hf i)) two_ne_zero).1 ?_
  rw [norm_div, div_pow, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 hc)), h_norm i, mul_pow,
    h_sq, hC]
  ring

end ClassField
