module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix

/-!
# Conjugate norm of restriction through a branching matrix

An integral branching matrix acts on Weyl values. A scalar of given norm
contributes the corresponding level logarithm to each conjugate.

## Relation to the literature

Source: undetermined.
-/

open NumberFields SchurModule

@[expose] public section



noncomputable section

namespace ThetaLift

open Finset Matrix Real NumberField

/-- The restriction bound after substituting the branch matrix and the level norm. -/
def BranchingRestrictionBound {E : Type} [Field E] [CMType E] {n n' : Type}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ κ' : InfinitePlace E → ℕ → ℕ} (σ : ℂ →+* ℂ)
    (N : ℕ) (β : InfinitePlace E → ℤ) (L : ℝ)
    (source : WeylIndex n κ → ℂ) (target : WeylIndex n' κ' → ℂ) : Prop :=
  weylNormSq (σ ∘ target) ≤
    exp (L - (∑ τ : InfinitePlace E, β τ : ℝ) * log N) * weylNormSq (σ ∘ source)

/-- Suppose the integral branching matrix has squared-norm bound `exp L` and
`z * star z = N`. Multiplying its output by `∏ τ, Φ τ (star z) ^ (-β τ)` changes the
conjugated squared-norm bound to `exp (L - (∑ τ, β τ) * log N)` times the squared norm of
the conjugated input. -/
lemma weylNormSq_smul_mulVec_le_of_mul_star {E : Type} [Field E] [CMType E]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ κ' : InfinitePlace E → ℕ → ℕ} (σ : ℂ →+* ℂ)
    (z : E) (N : ℕ) [NeZero N] (hz : z * star z = N)
    (β : InfinitePlace E → ℤ) (br : Matrix (WeylIndex n' κ') (WeylIndex n κ) ℤ)
    (L : ℝ) (hbr : ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤ exp L * weylNormSq ξ)
    (ξ : WeylIndex n κ → ℂ) :
    weylNormSq (σ ∘ ((∏ τ : InfinitePlace E, Φ τ (star z) ^ (-β τ)) • (br.map (↑) *ᵥ ξ))) ≤
      exp (L - (∑ τ : InfinitePlace E, β τ : ℝ) * log N) * weylNormSq (σ ∘ ξ) := by
  let c : ℂ := ∏ τ : InfinitePlace E, Φ τ (star z) ^ (-β τ)
  have hz_ne : z ≠ 0 :=
    left_ne_zero_of_mul (hz.trans_ne (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have log_z (τ : InfinitePlace E) : 2 * log ‖weightEmbedding σ τ z‖ = log N := by
    have h_mul : ‖weightEmbedding σ τ (z * star z)‖ = (N : ℝ) := by
      rw [hz, map_natCast, Complex.norm_natCast]
    have h_sq : ‖weightEmbedding σ τ z‖ ^ 2 = (N : ℝ) := by
      simpa [← sq, -RingHom.coe_comp] using h_mul
    simpa [log_pow] using congrArg log h_sq
  have h_vec : σ ∘ (br.map (↑) *ᵥ ξ) = br.map (↑) *ᵥ (σ ∘ ξ) := by
    funext i
    simp [Function.comp_def, σ.map_mulVec]
  have log_c : log (‖σ c‖ ^ 2) = -((∑ τ, β τ : ℝ) * log N) := by
    have h_norm_c : ‖σ c‖ = ∏ τ : InfinitePlace E, ‖weightEmbedding σ τ z‖ ^ (-β τ) := by
      simp [c, starRingEnd_apply (R := E)]
    have h_norm_ne (τ : InfinitePlace E) : ‖weightEmbedding σ τ z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero (weightEmbedding σ τ)).2 hz_ne)
    rw [h_norm_c, log_pow, log_prod fun τ _ ↦ zpow_ne_zero _ (h_norm_ne τ), mul_sum,
      sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [log_zpow, mul_left_comm, Nat.cast_ofNat, log_z τ, Int.cast_neg, neg_mul]
  calc
    _ = ‖σ c‖ ^ 2 * weylNormSq (br.map (↑) *ᵥ (σ ∘ ξ)) := by
      rw [weylNormSq_comp_smul, h_vec]
    _ ≤ ‖σ c‖ ^ 2 * (exp L * weylNormSq (σ ∘ ξ)) :=
      mul_le_mul_of_nonneg_left (hbr _) (sq_nonneg _)
    _ ≤ _ := by
      grw [← mul_assoc, le_exp_of_log_le log_c.le, ← exp_add, neg_add_eq_sub]
      exact weylNormSq_nonneg _

end ThetaLift
