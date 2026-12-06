module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs

/-!
# Critical pairs for quotients of lift characters

The difference of two stages gives the power of the corrected level character.
The weight and the evaluation point determine its critical pair.

## Relation to the literature

Source: undetermined.
-/

open ClassField NumberFields Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {allowed : Set (FinPlace E)} {weightUpper : ℝ}

/-- The pair at point `t) for two untwisted lift characters separated by `n) stages. -/
abbrev liftCharacterQuotientPair (χ : AutChar E) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (hχ : χ.HasWeight 0 ω) (hω : ∀ w ∉ allowed, ω w = 1)
    (t gap n : ℕ) (ht : 1 ≤ t) (h_lower : t ≤ n * gap)
    (h_upper : ((n * gap : ℕ) : ℝ) ≤ weightUpper) :
    CriticalPair E allowed t weightUpper where
  character := (upsilonU1 ^ (-gap : ℤ) * χ) ^ n
  negWeight _ := n * gap
  tamePart := ω ^ (n : ℤ)
  z := t
  hasWeight := by
    convert! ((hasWeight_upsilonU1_zpow (-gap : ℤ)).mul hχ).zpow n <;> simp
  tamePart_eq_one w hw := by simp [hω w hw]
  z_mem := ⟨ht, le_rfl⟩
  le_negWeight _ := h_lower
  negWeight_le _ := h_upper

end ThetaLift
