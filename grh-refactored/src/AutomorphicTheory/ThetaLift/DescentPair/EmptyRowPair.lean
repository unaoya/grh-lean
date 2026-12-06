module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs

/-!
# Empty-row critical pairs for a theta lift

## Relation to the literature

Source: undetermined.
-/

open ClassField NumberFields NumberField Weil

@[expose] public section


open Exchange

namespace ThetaLift

open Fintype AutChar WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}

/-- For `z = card n / 2`, the pair has `negWeight τ = z` at every infinite place and
character `χ.val.1 * (upsilonU1 ^ z)⁻¹`. Its tame part is `χ.val.2`.
The former name `AdmissibleData.emptyRowPair` used the standard bound and set of allowed places. -/
noncomputable def emptyRowPair (hAllowed : allowed.Finite)
    (h_bound : (pointUpper : ℝ) ≤ weightUpper) (n : Type) [Fintype n]
    (h_four_le : 4 ≤ card n) (h_le : card n ≤ pointUpper)
    (χ : tameChars hAllowed.toFinset) : CriticalPair E allowed pointUpper weightUpper :=
  let z := card n / 2
  let ν := χ.val.1
  let ψ := χ.val.2
  have hz_mem : z ∈ Set.Icc 1 pointUpper := ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩
  { character := ν * (upsilonU1 ^ z)⁻¹
    negWeight _ := z
    tamePart := ψ
    z := z
    hasWeight := by
      have hw : ν.HasWeight 0 ψ := χ.property.1
      have hm : (ν * (upsilonU1 ^ z)⁻¹).HasWeight (0 + -fun _ ↦ (z : ℤ)) (ψ * 1⁻¹) :=
        hw.mul (hasWeight_upsilonU1_pow z).inv
      rwa [zero_add, inv_one, mul_one] at hm
    tamePart_eq_one w hw := χ.property.2 w (by simpa using hw)
    z_mem := hz_mem
    le_negWeight _ := le_rfl
    negWeight_le _ := by
      have h_z : (z : ℝ) ≤ pointUpper := by exact_mod_cast hz_mem.2
      exact h_z.trans h_bound }

/-- If `card n = 2 * z`, then `rankTwist p.character n = χ.val.1`.
The tame part is `χ.val.2` and the row is empty because `p.negWeight τ - p.z = 0`
at every infinite place. The former name `AdmissibleData.emptyRowPair_spec` stated
these identities for the standard bounds and places. -/
lemma emptyRowPair_spec (hAllowed : allowed.Finite)
    (h_bound : (pointUpper : ℝ) ≤ weightUpper) (n : Type) [Fintype n]
    (h_four_le : 4 ≤ card n) (h_le : card n ≤ pointUpper)
    (h_even : 2 ∣ card n) (χ : tameChars hAllowed.toFinset) :
    let p := emptyRowPair hAllowed h_bound n h_four_le h_le χ
    (rankTwist p.character n = χ.val.1 ∧ p.tamePart = χ.val.2) ∧ p.HasEmptyRow n := by
  have hz : card n = 2 * (card n / 2) := (Nat.mul_div_cancel' h_even).symm
  refine ⟨⟨?_, rfl⟩, fun _ ↦ rfl, hz, ?_⟩
  · simp [emptyRowPair, rankTwist]
  · have h_z : 2 ≤ card n / 2 := by omega
    exact h_z

end ThetaLift

end
