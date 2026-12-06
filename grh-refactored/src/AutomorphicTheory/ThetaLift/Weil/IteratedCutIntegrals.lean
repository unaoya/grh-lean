module

public import AutomorphicTheory.ThetaLift.Weil.WeightedCutSums

/-!
# Iterating the archimedean and finite cuts of a period

Descending along the chain replaces the archimedean factor by a cut integral and the
finite factor by a weighted sum. The initial pairing specifies the level index.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section



noncomputable section

namespace ThetaLift.Seesaw

open Function

variable {A Q : ℕ → Type*} {m : ℕ}

/-- The archimedean factor after the cuts in coordinates `1, …, k`. At the initial
coordinate it is evaluation at `ξ₀` multiplied by the initial level index `c₀`. -/
def iteratedCutIntegral (ξ₀ : ∀ i, A i) (c₀ : ℂ)
    (integrate : ∀ i, i < m → (A i → ℂ) → ℂ) :
    (k : ℕ) → k < m → ((∀ i, A i) → ℂ) → ℂ
  | 0, _, a => c₀ * a ξ₀
  | k + 1, hk, a => iteratedCutIntegral ξ₀ c₀ integrate k (Nat.lt_of_succ_lt hk)
      fun ξ ↦ integrate (k + 1) hk (fun x ↦ a (update ξ (k + 1) x))

/-- Suppose transposing one lift preserves the pairing, and factoring the next
period makes the archimedean cut integral and the finite weighted sum the factors
of the preceding period. The pairing is the product of their iterates, with the
initial level index and the finite cut in coordinate zero. -/
theorem pairing_eq_iteratedCutIntegral_mul_weightedCutSum
    {Z : ∀ i, i < m → Type*}
    {ξ₀ : ∀ i, A i} {q₀ : ∀ i, Q i} {c₀ : ℂ}
    {integrate : ∀ i, i < m → (A i → ℂ) → ℂ}
    {points : ∀ i, i < m → Finset (Q i)} {μ : ∀ i, i < m → Q i → ℕ}
    {pairing : ∀ i (hi : i < m), Z i hi → ℂ}
    {Factors : ∀ i (hi : i < m), Z i hi → ((∀ j, A j) → ℂ) → ((∀ j, Q j) → ℂ) → Prop}
    {transpose : ∀ i (hi : i + 1 < m), Z (i + 1) hi → Z i (Nat.lt_of_succ_lt hi)}
    (k : ℕ) (hk : k < m)
    (h_zero : ∀ z a S, Factors 0 (Nat.zero_lt_of_lt hk) z a S →
      pairing 0 (Nat.zero_lt_of_lt hk) z = c₀ * a ξ₀ *
        weightedCutSumAt 0 (points 0 (Nat.zero_lt_of_lt hk)) (μ 0 (Nat.zero_lt_of_lt hk)) S q₀)
    (h_pair : ∀ i (hi : i + 1 ≤ k) z,
      pairing (i + 1) (hi.trans_lt hk) z = pairing i _ (transpose i (hi.trans_lt hk) z))
    (h_period : ∀ i (hi : i + 1 ≤ k) z a S, Factors (i + 1) (hi.trans_lt hk) z a S →
      Factors i _ (transpose i (hi.trans_lt hk) z)
        (fun ξ ↦ integrate (i + 1) (hi.trans_lt hk) (fun x ↦ a (update ξ (i + 1) x)))
        (weightedCutSumAt (i + 1) (points (i + 1) (hi.trans_lt hk)) (μ (i + 1) (hi.trans_lt hk)) S))
    (z : Z k hk) (a : (∀ j, A j) → ℂ) (S : (∀ j, Q j) → ℂ)
    (h_factor : Factors k hk z a S) :
    pairing k hk z = iteratedCutIntegral ξ₀ c₀ integrate k hk a *
      weightedCutSum q₀ points μ (k + 1) hk S := by
  induction k generalizing a S with
  | zero => exact h_zero z a S h_factor
  | succ k ih =>
    rw [h_pair k le_rfl]
    exact ih (Nat.lt_of_succ_lt hk) h_zero
      (fun i hi ↦ h_pair i (hi.trans (Nat.le_succ k)))
      (fun i hi ↦ h_period i (hi.trans (Nat.le_succ k))) _ _ _
      (h_period k le_rfl z a S h_factor)

end ThetaLift.Seesaw

end
