module

public import KeyTheorems.Exchange.Squares.LiftCharacterStageRatios
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist

/-!
# Normalized products of lift-character ratios

The ratio `firstPathScalarRatio scalar ϑ` divides `scalar ϑ` by its value at `1`.
For the lift characters indexed by stages `i + 1` and `j + 1` with `i, j < m`, its norm
is the product of the stage ratios, multiplied by `(ϑ.normQ : ℝ) ^ (e / 2 : ℝ)`.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace ThetaLift

/-- `firstPathScalarRatio scalar ϑ = (scalar ϑ : ℂ) / scalar 1`. -/
noncomputable def firstPathScalarRatio {T : Type*} [One T]
    (scalar : T → ℂˣ) (ϑ : T) : ℂ :=
  (scalar ϑ : ℂ) / (scalar 1 : ℂ)

open Finset in
/-- The quotient `firstPathScalarRatio scalar ϑ` is nonzero and equals `1`
at the trivial twist. Its norm is `(ϑ.normQ : ℝ) ^ (e / 2 : ℝ)` times the
product of the ratios for stages `i + 1` and `j + 1` with `i, j < m`. -/
lemma firstPathScalarRatio_spec_of_liftWeights
    {E : Type} [Field E] [CMType E] [WeilData E] {levelModulus m halfGap t : ℕ}
    {χ₀ χ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {allowed : Set (FinPlace E)}
    {B : ℝ} {e : ℤ} (scalar : ClassField.MFoldTwist E levelModulus m → ℂˣ)
    (h_modulus : ClassField.HasAbsUpToNormPower
      (fun ϑ : ClassField.MFoldTwist E levelModulus m ↦ ϑ.normQ) (fun ϑ ↦ (scalar ϑ : ℂ))
      (∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
        turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) allowed t i j) e)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω allowed
      {n | ∃ i j : ℕ, i < m ∧ j < m ∧ n = (i + 1 + (j + 1) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_bound : ∀ i < m, ∀ v, (liftWeightAt (weight v) halfGap (i + 1) : ℝ) ≤ B)
    (h_finite : allowed.Finite) :
    (∀ ϑ, firstPathScalarRatio scalar ϑ ≠ 0) ∧ firstPathScalarRatio scalar 1 = 1 ∧
    ∀ ϑ, ‖firstPathScalarRatio scalar ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
        turnRatio χ₀ χ (2 * halfGap) allowed t i j ϑ := by
  let F : ClassField.MFoldTwist E levelModulus m → ℝ :=
    ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
      turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) allowed t i j
  have hF (ϑ : ClassField.MFoldTwist E levelModulus m) :
      F ϑ = ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
        turnRatio χ₀ χ (2 * halfGap) allowed t i j ϑ := by
    simp only [F, Finset.prod_apply]
  have h_ratio (i j : ℕ) (hi : i < m) (hj : j < m) :
      ClassField.IsRamifiedRatio allowed t (2 * B)
        (turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) allowed t i j) := by
    let p := squarePair halfGap t i j allowed (2 * B) h₀ h_level.hasWeight h_level.eq_one_off ht h_half
      (fun v ↦ by
        rw [Nat.cast_add]
        linarith [h_bound i hi v, h_bound j hj v])
    exact isRamifiedRatio_turnRatio χ₀ χ (2 * halfGap) p (h_level.pow_ne_one_iff _ ⟨i, j, hi, hj, rfl⟩) rfl rfl hj
  have h_one : F 1 = 1 := by
    rw [hF]
    exact prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦
      (h_ratio i j (mem_range.1 hi) (mem_range.1 hj)).apply_one h_finite
  have h_nonneg (ϑ : ClassField.MFoldTwist E levelModulus m) : 0 ≤ F ϑ := by
    rw [hF]
    exact prod_nonneg fun i hi ↦ prod_nonneg fun j hj ↦
      (h_ratio i j (mem_range.1 hi) (mem_range.1 hj)).nonneg ϑ
  have h_norm := ClassField.HasAbsUpToNormPower.norm_div_eq h_modulus
    (base := (1 : ClassField.MFoldTwist E levelModulus m))
    (by simp [ClassField.toAutChar_one_and_toTwist_one_and_Q_one (E := E) (levelModulus := levelModulus) (m := m)])
    h_one h_nonneg (scalar 1).ne_zero
  refine ⟨fun ϑ ↦ div_ne_zero (scalar ϑ).ne_zero (scalar 1).ne_zero,
    div_self (scalar 1).ne_zero, fun ϑ ↦ ?_⟩
  simpa only [firstPathScalarRatio, Finset.prod_apply] using h_norm ϑ

end ThetaLift

end
