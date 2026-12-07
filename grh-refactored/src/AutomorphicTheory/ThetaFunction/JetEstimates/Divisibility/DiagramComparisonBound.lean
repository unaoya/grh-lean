module

public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison

/-!
# The diagram comparison loss bound

## Relation to the literature

Source: undetermined.
-/

public section

open SchurModule

namespace ThetaFunction

open Finset Real in
/-- The bound for `diagramComparisonLoss` is the sum of the accumulated error, low-column
allowance, ramified overlap allowance and factorial loss. -/
lemma diagramComparisonLoss_le_of_lowColumnCount_le
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] (d p N : ℕ) [Fact d.Prime] [Fact p.Prime]
    (columns : Φ → ℕ → ℕ) (partner : ℕ → Equiv.Perm Φ) (S : Finset Φ)
    (weight : Φ → ℕ) (cutoff ε overlapBound : ℝ)
    (h_low : ∀ τ, (lowColumnCount columns N τ : ℝ) ≤ weight τ + ε)
    (h_overlap : p = d → ∀ τ, columnBoxOverlapBound p columns N S τ (partner 0 τ) 0 ≤
      3 * overlapBound) :
    diagramComparisonLoss d p N columns partner S cutoff ε ≤
      piPrimeValuation d p * Fintype.card Φ * Nat.clog p ⌈cutoff⌉₊ * (2 * ε) +
        gammaPrime d p * (∑ τ : Φ, ((weight τ : ℝ) + ε)) +
        (if p = d then 1 / 2 * (Fintype.card Φ * (3 * overlapBound)) else 0) +
        Fintype.card Φ * (N ^ 3 * (1 + logb p (max (boxes columns N) 1 : ℕ))) := by
  unfold diagramComparisonLoss
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ ↦ h_low τ) (gammaPrime_nonneg d p)
  · split_ifs with hp
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        (sum_le_sum (s := univ) fun τ _ ↦ h_overlap hp τ)
    · exact le_rfl
  · exact (directionJetFactorialLoss_le p _ N (boxes columns N)).trans_eq (by ring)

end ThetaFunction
