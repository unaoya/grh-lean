module

public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.LValueRatios
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-!
# Ratios of Hecke values for two lift characters

The product of the two untwisted lift characters gives a critical pair. The
ratio evaluates it after twisting by the power attached to one of the two stages.
-/

open AutomorphicForm ClassField DiscreteSeries NumberFields SchurModule UnitaryGroups Weil
open Weil.Rows

@[expose] public section

namespace ThetaLift

/-- Multiply the Hecke-value ratios up to `t` for the product of the lift characters from
stages `q` and `p`, with the twist raised to `p`. -/
noncomputable abbrev liftCharacterNormRatioProd {E : Type} [Field E] [CMType E] [WeilData E]
    {levelModulus m : ℕ} (χ₀ χ : AutChar E) (gap : ℕ)
    (allowed : Set (FinPlace E)) (t q p : ℕ) (ϑ : MFoldTwist E levelModulus m) : ℝ :=
  (untwistedLiftChar χ₀ χ gap q * untwistedLiftChar χ₀ χ gap p).lValueNormRatioProd
    (ϑ.toAutChar ^ p) allowed ϑ.Q t

/-- The two lift characters give a critical pair with the sum of their lift weights. -/
noncomputable def liftCharacterCriticalPair {E : Type} [Field E] [CMType E] [WeilData E]
    {χ₀ χ : AutChar E} {κ : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (halfGap t q p : ℕ) (allowed : Set (FinPlace E)) (weightUpper : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (κ v) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (hOff : ∀ w ∉ allowed, ω w = 1)
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_cap : ∀ v, ((liftWeightAt (κ v) halfGap p +
      liftWeightAt (κ v) halfGap q : ℕ) : ℝ) ≤ weightUpper) :
    CriticalPair E allowed t weightUpper where
  character := untwistedLiftChar χ₀ χ (2 * halfGap) q *
    untwistedLiftChar χ₀ χ (2 * halfGap) p
  negWeight := fun v ↦ liftWeightAt (κ v) halfGap p + liftWeightAt (κ v) halfGap q
  tamePart := ω ^ (q + p : ℤ)
  z := t
  hasWeight := by
    have h_q := untwistedLiftChar_hasWeight h₀ hχ (2 * halfGap) q
    have h_p := untwistedLiftChar_hasWeight h₀ hχ (2 * halfGap) p
    have h_weight : ∀ v : NumberField.InfinitePlace E,
        (-(liftWeightAt (κ v) halfGap p + liftWeightAt (κ v) halfGap q : ℤ)) =
          -((liftWeightAt (κ v) halfGap 0 + q * (2 * halfGap) : ℕ) : ℤ) +
          -((liftWeightAt (κ v) halfGap 0 + p * (2 * halfGap) : ℕ) : ℤ) := by
      intro v
      simp only [liftWeightAt, shiftedWeightAt, Nat.cast_add, Nat.cast_mul]
      ring
    simpa only [← zpow_add, h_weight, Pi.add_apply, Nat.cast_add] using! h_q.mul h_p
  tamePart_eq_one := by
    intro w hw
    rw [← Nat.cast_add, zpow_natCast, Pi.pow_apply, hOff w hw, one_pow]
  z_mem := ⟨ht, le_rfl⟩
  le_negWeight v := h_half.trans
    ((halfGap_le_liftWeightAt (κ v) halfGap p).trans (Nat.le_add_right _ _))
  negWeight_le := h_cap

/-- `HasWeightZeroAndPowerTameSupport χ ω chosen powers` specifies weight zero,
tame part `ω` supported in `chosen` and support exactly `chosen` for each `ω ^ n`
with `n ∈ powers`. -/
structure HasWeightZeroAndPowerTameSupport {E : Type} [Field E] [CMType E]
    (χ : AutChar E) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (chosen : Set (FinPlace E)) (powers : Set ℤ) : Prop where
  /-- The character has weight zero and tame part `ω`. -/
  hasWeight : χ.HasWeight 0 ω
  /-- The tame part is trivial at places outside `chosen`. -/
  eq_one_off : ∀ w ∉ chosen, ω w = 1
  /-- A specified power is nontrivial precisely at the places in `chosen`. -/
  pow_ne_one_iff : ∀ n ∈ powers, ∀ w, (ω ^ n) w ≠ 1 ↔ w ∈ chosen

/-- Restrict the exact support requirement to a subset of the powers. -/
lemma HasWeightZeroAndPowerTameSupport.mono_powers
    {E : Type} [Field E] [CMType E] {χ : AutChar E}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {chosen : Set (FinPlace E)}
    {powers powers' : Set ℤ} (h : HasWeightZeroAndPowerTameSupport χ ω chosen powers)
    (h_subset : powers' ⊆ powers) : HasWeightZeroAndPowerTameSupport χ ω chosen powers' :=
  ⟨h.hasWeight, h.eq_one_off, fun n hn ↦ h.pow_ne_one_iff n (h_subset hn)⟩

end ThetaLift

end
