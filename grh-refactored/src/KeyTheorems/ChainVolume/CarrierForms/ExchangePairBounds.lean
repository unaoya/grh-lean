module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices

/-!
# Characters and Hecke multiplicities of exchange pairs

## Relation to the literature

Source: undetermined.
-/

open ClassField NumberFields Weil

@[expose] public section


open Exchange


noncomputable section

namespace Exchange

open WeilData

/-- The three critical pairs of the carrier exchanges. At the middle index the splitting
character shifts the weight of the untwisted lift. At a signed index it sets the weight to
the evaluation point, while the corresponding power of the level character supplies the
tame part. -/
def threeExchangeCriticalPair {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {t : ℕ} {bound : ℝ}
    (m k j : ℕ) {lift level : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {localChar : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_lift : lift.HasWeight (fun v ↦ -(weight v : ℤ)) (localChar ^ (j : ℤ)))
    (h_level : level.HasWeight 0 localChar)
    (h_support : ∀ w ∉ allowed, localChar w = 1)
    (h_m : 2 ≤ m) (h_main : mainPairPoint m k ≤ t)
    (h_min : ∀ v, j + (t - 11 * m - 1) / 2 + mainPairPoint m k ≤ weight v)
    (h_max : ∀ v, (weight v : ℝ) ≤ bound) :
    Option ℤˣ → ClassField.CriticalPair E allowed t bound
  | none =>
    let n := j + (t - 11 * m - 1) / 2
    { character := lift * upsilonU1 ^ n
      negWeight v := weight v - n
      tamePart := localChar ^ (j : ℤ)
      z := mainPairPoint m k
      hasWeight := (h_lift.mul_upsilonU1_pow n).of_weight_eq <|
        funext fun v ↦ by
          have hn : n ≤ weight v := le_self_add.trans (h_min v)
          omega
      tamePart_eq_one w hw := by rw [Pi.pow_apply, h_support w hw, one_zpow]
      z_mem := ⟨by unfold mainPairPoint; omega, h_main⟩
      le_negWeight v := Nat.le_sub_of_add_le' (h_min v)
      negWeight_le v := (Nat.mono_cast (Nat.sub_le _ n)).trans (h_max v) }
  | some s =>
    have h_point : signPoint m s ≤ m := by
      unfold signPoint
      split <;> omega
    have h_m_main : m ≤ mainPairPoint m k := by unfold mainPairPoint; omega
    { character := (upsilonU1 ^ signPoint m s)⁻¹ * level ^ ((s : ℤ) * j)
      negWeight _ := signPoint m s
      tamePart := localChar ^ ((s : ℤ) * j)
      z := signPoint m s
      hasWeight := by simpa using!
        (hasWeight_upsilonU1_pow (signPoint m s)).inv.mul (h_level.zpow (s * j))
      tamePart_eq_one w hw := by rw [Pi.pow_apply, h_support w hw, one_zpow]
      z_mem := ⟨by unfold signPoint; split <;> omega, h_point.trans (h_m_main.trans h_main)⟩
      le_negWeight _ := le_rfl
      negWeight_le v := by
        have hv := h_min v
        have h_le : signPoint m s ≤ weight v := by omega
        exact (Nat.mono_cast h_le).trans (h_max v) }

end Exchange

/-- The tame part of each of the three exchange pairs is the indicated signed power of the
level character. The main pair uses the positive power. -/
theorem Exchange.threeExchangeCriticalPair_tamePart
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {t : ℕ} {bound : ℝ}
    {m k j : ℕ} {lift level : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {localChar : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {h_lift : lift.HasWeight (fun v ↦ -(weight v : ℤ)) (localChar ^ (j : ℤ))}
    {h_level : level.HasWeight 0 localChar}
    {h_support : ∀ w ∉ allowed, localChar w = 1}
    {h_m : 2 ≤ m} {h_main : Exchange.mainPairPoint m k ≤ t}
    {h_min : ∀ v, j + (t - 11 * m - 1) / 2 + Exchange.mainPairPoint m k ≤ weight v}
    {h_max : ∀ v, (weight v : ℝ) ≤ bound} (sign : Option ℤˣ) :
    (Exchange.threeExchangeCriticalPair m k j h_lift h_level h_support h_m h_main h_min h_max
      sign).tamePart = localChar ^ ((↑(sign.getD 1) : ℤ) * j) := by
  cases sign with
  | none =>
    rw [Option.getD, Units.val_one, one_mul]
    rfl
  | some _ => rfl


open Finset in
/-- The doubled sum of a constant `a` over the main Hecke indices is `k * a`
when the column rank `k` is even. -/
theorem Exchange.two_mul_sum_heckeMainIndices_const
    (m k : ℕ) (hk : Even k) (a : ℝ) :
    2 * (∑ _ : ↥(Exchange.heckeMainIndices m k), a) = k * a := by
  have h_card : (2 : ℝ) * Fintype.card (↥(Exchange.heckeMainIndices m k)) = k := by
    rw [Fintype.card_coe]
    exact_mod_cast Exchange.two_mul_card_heckeMainIndices m k hk
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, h_card]
