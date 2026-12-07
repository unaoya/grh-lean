module

public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs

/-!
# Rank bounds for the rank-one indices of a main pair

The bounds follow from the rank of a main pair and the endpoints of its evaluation range.
-/

open NumberFields

@[expose] public section

namespace ClassField.CriticalPair

open Fintype NumberField Real

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper : ℕ} {weightUpper : ℝ} {p : CriticalPair E allowed pointUpper weightUpper}
  {j m r : ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {liftWeightAtJ : InfinitePlace E → ℕ}

/-- A main pair has rank at least four. Its rank is at most `pointUpper` if twice the upper
bound on its point is at most `pointUpper`. -/
lemma IsMainPair.card_rankOneIndex_mem_Icc (hp : p.IsMainPair j m r ω liftWeightAtJ)
    (hr : 2 * r ≤ pointUpper) : card (RankOneIndex p.z) ∈ Set.Icc 4 pointUpper := by
  obtain ⟨h_card, h_two⟩ := hp.hasLiftRank
  have hz := hp.z_mem.2
  rw [h_card]
  exact ⟨by omega, (Nat.mul_le_mul_left 2 hz).trans hr⟩

end ClassField.CriticalPair

namespace ClassField.CriticalPair

open NumberField Fintype

/-- The last of the four rank-one blocks has at least four indices, and no more than the
allowed rank, under bounds on the two endpoints for the main pair's evaluation point. -/
lemma IsMainPair.lastBlockRank_bounds
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ} {p : CriticalPair E allowed pointUpper weightUpper}
    {j m r : ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {liftWeightAtJ : InfinitePlace E → ℕ}
    (hp : p.IsMainPair j m r ω liftWeightAtJ) (hm : 11 ≤ m) (hr : 2 * r ≤ pointUpper) :
    12 ≤ p.z ∧ 2 * p.z - 20 ≤ pointUpper := by
  obtain ⟨h_min, h_max⟩ := hp.z_mem
  exact ⟨by omega, by omega⟩

end ClassField.CriticalPair
