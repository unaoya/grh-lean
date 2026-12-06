module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import AutomorphicTheory.ThetaLift.Weil.WeightedCutSums

/-!
# Admissibility of weighted finite cuts

Representatives in a cut can be lifted to prescribed sets of admissible points.
Integrality and the conjugate norm bounds for the weights persist under successive cuts.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

open Finset Function

variable {A Q : ℕ → Type*} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {n : ℕ} {bounded : Prop} {B : ℝ} (embed : ∀ i, A i → Q i)

/-- A weighted sum in one coordinate is an admissible combination of values
at lifted tuples, with denominator one and size at most `B`. -/
theorem isAdmissibleCombination_weightedCutSumAt (k : ℕ)
    (points : Finset (Q k)) (μ : Q k → ℕ)
    (hLift : ∀ x ∈ points, ∃ a, embed k a = x)
    (hInt : ∀ x ∈ points, (1 : ℂ) * (μ x : ℂ)⁻¹ ∈ integralAway n)
    (hSize : bounded → ∀ σ : ℂ ≃+* ℂ, ∑ x ∈ points, ‖σ (μ x : ℂ)⁻¹‖ ≤ B)
    (S : (∀ i, Q i) → M) (y : ∀ i, A i) :
    IsAdmissibleCombination (fun y' : ∀ i, A i ↦ S (fun i ↦ embed i (y' i)))
      Set.univ n 1 bounded B (weightedCutSumAt k points μ S (fun i ↦ embed i (y i))) := by
  refine .of_eq_isOfFinOrder_smul (.of_sum (fun x hx ↦ ?_) hSize) fun x hx ↦ ?_
  · simpa only [Nat.cast_one] using hInt x hx
  · obtain ⟨a, ha⟩ := hLift x hx
    refine ⟨1, .one, update y k a, Set.mem_univ _, ?_⟩
    rw [one_smul, ← ha]
    exact congrArg S (funext (apply_update embed y k a)).symm

/-- After `k` cuts with denominator-one weights and size at most `B` per cut,
the weighted sum is an admissible combination of size at most `B ^ k`. -/
theorem isAdmissibleCombination_weightedCutSum {m : ℕ} (hB : 0 ≤ B) (base : ∀ i, A i)
    (points : ∀ i, i < m → Finset (Q i)) (μ : ∀ i, i < m → Q i → ℕ)
    (hLift : ∀ i hi x, x ∈ points i hi → ∃ a, embed i a = x)
    (hInt : ∀ i hi x, x ∈ points i hi → (1 : ℂ) * (μ i hi x : ℂ)⁻¹ ∈ integralAway n)
    (hSize : ∀ i hi, bounded → ∀ σ : ℂ ≃+* ℂ, ∑ x ∈ points i hi, ‖σ (μ i hi x : ℂ)⁻¹‖ ≤ B)
    (k : ℕ) (hk : k ≤ m) (S : (∀ i, Q i) → M) :
    IsAdmissibleCombination (fun y : ∀ i, A i ↦ S (fun i ↦ embed i (y i))) Set.univ n 1
      bounded (B ^ k) (weightedCutSum (fun i ↦ embed i (base i)) points μ k hk S) := by
  induction k generalizing S with
  | zero => simpa only [pow_zero, weightedCutSum] using .single base (Set.mem_univ base)
  | succ k ih =>
    rw [weightedCutSum]
    exact (ih (Nat.le_of_succ_le hk) (weightedCutSumAt k (points k hk) (μ k hk) S)).bind 1 B
      (fun y _ ↦ isAdmissibleCombination_weightedCutSumAt embed k (points k hk) (μ k hk)
        (hLift k hk) (hInt k hk) (hSize k hk) S y) (one_mul 1).dvd
      (fun _ ↦ by rw [abs_of_nonneg hB, pow_succ])

end ThetaLift.Seesaw

end
