module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists

/-!
# Characters of the successive theta lifts

The untwisted character at stage `j` is the initial character times the `j`-th power of the
level character corrected by the splitting character. A tame twist multiplies the automorphic
character and its residue characters by the corresponding weight-zero factors.
-/

open ClassField NumberFields Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open NumberField WeilData

variable {E : Type} [Field E] [CMType E] {levelModulus : ℕ}

/-- The tame part at stage `j`, the residue characters `ω_w ^ j * ϑ.tamePart w`. -/
def liftTamePart (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : TameChar E levelModulus) (j : ℕ) : (w : FinPlace E) → MulChar (ResField w) ℂ :=
  ω ^ (j : ℤ) * ϑ.tamePart

/-- The tame part is the product of the two families of residue characters. -/
lemma liftTamePart_eq (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : TameChar E levelModulus) (j : ℕ) :
    liftTamePart ω ϑ j = ω ^ (j : ℤ) * ϑ.tamePart := rfl

/-- At a finite place, evaluate the two factors of the tame part there. -/
@[simp]
lemma liftTamePart_apply (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : TameChar E levelModulus) (j : ℕ) (w : FinPlace E) :
    liftTamePart ω ϑ j w = ω w ^ (j : ℤ) * ϑ.tamePart w := rfl

/-- The residue character is trivial where both the level character and the twist are trivial. -/
lemma liftTamePart_eq_one (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : TameChar E levelModulus) (j : ℕ) {w : FinPlace E}
    (hω : ω w = 1) (hw : w ∉ ϑ.Q) : liftTamePart ω ϑ j w = 1 := by
  simp [hω, ϑ.tamePart_eq_one w hw]

variable [WeilData E]

/-- The untwisted character at stage `j` is `χ₀ * (υ ^ (-gap) * χ) ^ j`, where `υ` is
the restriction of the splitting character to the norm-one adeles. -/
def untwistedLiftChar (χ₀ χ : AutChar E) (gap j : ℕ) : AutChar E :=
  χ₀ * (upsilonU1 ^ (-gap : ℤ) * χ) ^ j

/-- The product formula for the untwisted character. -/
lemma untwistedLiftChar_eq (χ₀ χ : AutChar E) (gap j : ℕ) :
    untwistedLiftChar χ₀ χ gap j = χ₀ * (upsilonU1 ^ (-gap : ℤ) * χ) ^ j := rfl

/-- The untwisted character at stage `j`, multiplied by the automorphic character of `ϑ`. -/
def liftChar (χ₀ χ : AutChar E) (gap : ℕ) (ϑ : TameChar E levelModulus) (j : ℕ) : AutChar E :=
  untwistedLiftChar χ₀ χ gap j * ϑ.toAutChar

/-- The automorphic character of the twist multiplies the untwisted character. -/
lemma liftChar_eq (χ₀ χ : AutChar E) (gap : ℕ) (ϑ : TameChar E levelModulus) (j : ℕ) :
    liftChar χ₀ χ gap ϑ j = untwistedLiftChar χ₀ χ gap j * ϑ.toAutChar := rfl

/-- In a chain the twist at stage `j` is `ϑ.pow j`. -/
abbrev chainChar (χ₀ χ : AutChar E) (gap : ℕ) (ϑ : TameChar E levelModulus) (j : ℕ) : AutChar E :=
  liftChar χ₀ χ gap (ϑ.pow j) j

/-- At stage `j` the splitting character adds `-j * gap` to the initial weight and the
residue characters are `ω ^ j`. -/
lemma untwistedLiftChar_hasWeight
    {χ₀ χ : AutChar E} {κ₀ : InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h₀ : χ₀.HasWeight (fun v ↦ -(κ₀ v : ℤ)) 1) (hχ : χ.HasWeight 0 ω) (gap j : ℕ) :
    (untwistedLiftChar χ₀ χ gap j).HasWeight
      (fun v ↦ -((κ₀ v + j * gap : ℕ) : ℤ)) (ω ^ (j : ℤ)) := by
  have h_step : (upsilonU1 ^ (-gap : ℤ) * χ).HasWeight (fun _ ↦ -gap) ω := by
    simpa only [add_zero, one_mul] using (hasWeight_upsilonU1_zpow (-gap : ℤ)).mul hχ
  have h_weight : (fun v : InfinitePlace E ↦ -((κ₀ v + j * gap : ℕ) : ℤ)) =
      (fun v ↦ -(κ₀ v : ℤ)) + (j : ℤ) • fun _ ↦ (-gap : ℤ) := by
    funext v
    simp only [Nat.cast_add, Nat.cast_mul, Pi.add_apply, Pi.smul_apply]
    rw [Int.zsmul_eq_mul]
    ring
  rw [h_weight, untwistedLiftChar, ← zpow_natCast]
  simpa only [one_mul] using h₀.mul (h_step.zpow j)

/-- A tame twist keeps the weight and multiplies the residue characters. -/
lemma liftChar_hasWeight
    {χ₀ χ : AutChar E} {κ₀ : InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h₀ : χ₀.HasWeight (fun v ↦ -(κ₀ v : ℤ)) 1) (hχ : χ.HasWeight 0 ω)
    (gap : ℕ) (ϑ : TameChar E levelModulus) (j : ℕ) :
    (liftChar χ₀ χ gap ϑ j).HasWeight
      (fun v ↦ -((κ₀ v + j * gap : ℕ) : ℤ)) (liftTamePart ω ϑ j) := by
  simpa only [liftChar, liftTamePart, add_zero] using
    (untwistedLiftChar_hasWeight h₀ hχ gap j).mul ϑ.hasWeight

end ThetaLift
