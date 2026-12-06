module

public import AutomorphicTheory.ThetaLift.EdgePairs.PairScaling
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-!
# Residue matrix counts for a pair of lifts

The four blocks of entries in the coefficient denominator are bounded using
the same upper bound on the ranks.

## Relation to the literature

Source: undetermined.
-/

open NumberFields UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

open Ideal NumberField

/-- The residue matrix counts of two lower edges and of the joined upper
pair multiply to a divisor of the fourth power of the residue matrix count
for square matrices of size `r`. The six basis ranks are at most `r`. -/
theorem matrixCounts_pair_dvd_fourth_power
    {E : Type} [Field E] [CMType E] {I₀ I₁ I₂ X₀ X₁ X₂ : Type}
    [Fintype I₀] [Fintype I₁] [Fintype I₂] [Fintype X₀] [Fintype X₁] [Fintype X₂]
    (β : 𝓞 E) (hβ : β ≠ 0) (r : ℕ)
    (hI₀ : Fintype.card I₀ ≤ r) (hI₁ : Fintype.card I₁ ≤ r) (hI₂ : Fintype.card I₂ ≤ r)
    (hX₀ : Fintype.card (X₀ ⊕ Unit) ≤ r) (hX₁ : Fintype.card X₁ ≤ r)
    (hX₂ : Fintype.card (X₂ ⊕ Unit) ≤ r) :
    absNorm (span {β}) ^ Fintype.card (I₁ × I₀) *
        absNorm (span {β}) ^ Fintype.card (I₂ × I₁) *
        Nat.card (PairIndex X₀ X₂ × X₁ → Ô E ⧸ span {algebraMap (𝓞 E) (Ô E) β}) ∣
      (absNorm (span {β}) ^ r ^ 2) ^ 4 := by
  have h_entries :
      Fintype.card I₁ * Fintype.card I₀ + Fintype.card I₂ * Fintype.card I₁ +
          (Fintype.card (X₀ ⊕ Unit) + Fintype.card (X₂ ⊕ Unit)) * Fintype.card X₁ ≤ r ^ 2 * 4 := by
    calc
      _ ≤ r * r + r * r + (r + r) * r := by gcongr
      _ = r ^ 2 * 4 := by ring
  rw [Nat.card_fun, card_Ô_quot_span hβ, Nat.card_eq_fintype_card, ← pow_add, ← pow_add, ← pow_mul]
  exact pow_dvd_pow _ <| by
    simpa only [Fintype.card_prod, Fintype.card_sum (α := X₀ ⊕ Unit)] using h_entries

end ThetaLift.Seesaw

end
