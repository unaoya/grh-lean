module

public import AutomorphicTheory.AutomorphicForm.GLn.DualPairingBounds

/-!
# Clearing denominators in periods recovered by dual pairings

A period identity writes each dual pairing as a common scalar times a period.
The hook number and the period denominator give one scale that clears the
coordinates and has an explicit cost in the conjugated Weyl norm.

## Relation to the literature

Source: undetermined.
-/

open FormalSeries Matrix MatrixAlgebra NumberField NumberFields Real SchurModule

@[expose] public section


noncomputable section

namespace AutomorphicForm

open scoped Classical in
/-- The scale that turns the period coefficient into the hook number times the
period denominator. If that coefficient vanishes, the scale is one. -/
def periodPairingScale (hook : ℤ) (denominator : ℕ) (β : ℂ) : ℂ :=
  if β = 0 then 1 else (hook : ℂ) * denominator / β

lemma periodPairingScale_ne_zero {H : ℤ} {N : ℕ} (hH : H ≠ 0) (hN : N ≠ 0)
    (β : ℂ) : periodPairingScale H N β ≠ 0 := by
  by_cases hβ : β = 0 <;> simp [periodPairingScale, hβ, hH, hN]

open scoped Classical in
/-- The product of the scale and the coefficient, including a vanishing coefficient. -/
lemma periodPairingScale_mul (H : ℤ) (N : ℕ) (β : ℂ) :
    periodPairingScale H N β * β = (H : ℂ) * ((if β = 0 then (0 : ℂ) else 1) * N) := by
  by_cases hβ : β = 0 <;> simp [periodPairingScale, hβ]

namespace IsDualPairing

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ}
  {ζ : WeylIndex n κ → ℂ} {Ξ : (WeylIndex n κ' → ℂ) → ℂ}

open scoped Classical in
omit [DecidableEq n] in
private lemma period_pairing_smul (N : ℕ) (β : ℂ)
    (h_period : ∀ v, v ⬝ᵥ A.map (↑) *ᵥ ζ = β * Ξ v)
    (v : WeylIndex n κ' → ℂ) :
    v ⬝ᵥ A.map (↑) *ᵥ (periodPairingScale (hookNumber κ' (rankAt fun _ ↦ n)) N β • ζ) =
      (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) * (if β = 0 then 0 else N * Ξ v) := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, h_period, ← mul_assoc, periodPairingScale_mul]
  by_cases hβ : β = 0 <;> simp [hβ, mul_assoc]

/-- Clearing the periods of integral dual test vectors clears the coordinates
of the scaled value. -/
lemma mem_subring_smul_of_period_pairing (hA : IsDualPairing κ κ' e e' l A)
    (R : Subring ℂ) (N : ℕ) (β : ℂ)
    (h_period : ∀ v, v ⬝ᵥ A.map (↑) *ᵥ ζ = β * Ξ v)
    (h_int : ∀ w : WeylIndex n κ' → ℤ, N * Ξ (Int.cast ∘ w) ∈ R)
    (i : WeylIndex n κ) :
    (periodPairingScale (hookNumber κ' (rankAt fun _ ↦ n)) N β • ζ) i ∈ R := by
  classical
  refine hA.mem_subring_of_pairing_eq_hookNumber_mul R (fun w ↦ ?_) i
  refine ⟨if β = 0 then 0 else N * Ξ (Int.cast ∘ w), ?_,
    period_pairing_smul N β h_period (Int.cast ∘ w)⟩
  by_cases hβ : β = 0 <;> simp [hβ, h_int w]

/-- A bound on the conjugated period gives a squared norm bound for the
scaled value with the hook number and denominator as factors. -/
lemma weylNormSq_smul_le_of_period_pairing (hA : IsDualPairing κ κ' e e' l A)
    (σ : ℂ ≃+* ℂ) (N : ℕ) (β : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h_period : ∀ v, v ⬝ᵥ A.map (↑) *ᵥ ζ = β * Ξ v)
    (h_bound : ∀ v, ‖σ (Ξ v)‖ ≤ C * √(weylNormSq (σ ∘ v))) :
    weylNormSq (σ ∘ (periodPairingScale (hookNumber κ' (rankAt fun _ ↦ n)) N β • ζ)) ≤
      ((hookNumber κ' (rankAt fun _ ↦ n) : ℝ) * N * C) ^ 2 := by
  have h_hook : (0 : ℝ) ≤ hookNumber κ' (rankAt fun _ ↦ n) := by
    exact_mod_cast hookNumber_pos.le
  refine hA.weylNormSq_le_of_norm_pairing_le σ (by positivity) fun v ↦ ?_
  rw [period_pairing_smul N β h_period]
  by_cases hβ : β = 0
  · simp only [hβ, ite_true, mul_zero, map_zero, norm_zero]
    positivity
  · calc
      _ = ((hookNumber κ' (rankAt fun _ ↦ n) : ℝ) * N) * ‖σ (Ξ v)‖ := by
        simp [hβ, abs_of_nonneg h_hook, mul_assoc]
      _ ≤ _ := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left (h_bound v) (mul_nonneg h_hook (Nat.cast_nonneg N)))

end IsDualPairing

end AutomorphicForm

end
