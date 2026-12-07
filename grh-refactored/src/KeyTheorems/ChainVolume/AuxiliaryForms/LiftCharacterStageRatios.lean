module

public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import KeyTheorems.ChainVolume.AuxiliaryForms.TurnNormRatios
public import KeyTheorems.Exchange.Squares.LiftCharacterRatios

/-!
# Norm ratios and characters of two lift stages

Ramified ratios of lift characters, the rank twist of their product, and the bounds for the two stages.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra MatrixAlgebra.Exchange
  NumberFields NumberFields.Exchange
  SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace ClassField

/-- Dividing by a line factor whose inverse squared norm is a power of the residue-ring order
preserves the norm law when that order is a common multiple of the twisting norms. -/
lemma HasAbsUpToSomeNormPower.div_of_norm_sq_mul_residueCard_eq_one
    {E T : Type} [Field E] [CMType E] (𝔪 : T → Modulus E)
    {q : T → ℕ} (h_q : ∀ θ, q θ ≠ 0) {a : ℕ}
    (h_card : ∀ θ, Fintype.card (𝔪 θ).ResidueRing = a * q θ)
    {c line : T → ℂˣ} {f : T → ℝ} {n : ℕ}
    (h_c : HasAbsUpToSomeNormPower q (fun θ ↦ (c θ : ℂ)) f)
    (h_line : ∀ θ, ‖(line θ : ℂ)‖ ^ 2 * Fintype.card (𝔪 θ).ResidueRing ^ n = 1) :
    HasAbsUpToSomeNormPower q (fun θ ↦ ((c θ / line θ : ℂˣ) : ℂ)) f := by
  have h_inv : HasAbsUpToSomeNormPower q (fun θ ↦ (line θ : ℂ)⁻¹) 1 :=
    ⟨n, HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow 𝔪 q a h_card 1 n (fun θ ↦ by
      simpa [norm_inv, ← inv_pow] using inv_eq_of_mul_eq_one_right (h_line θ))⟩
  simpa [Units.val_div_eq_div_val, div_eq_mul_inv, Pi.mul_def] using h_c.mul h_q h_inv

end ClassField

namespace ThetaLift

/-- The ratio of the turn at `(i, j)` is the product over `1 ≤ s ≤ t` of the
ratios of Hecke values of the product of the two untwisted lift characters
at the twist raised to `j + 1`. -/
noncomputable def turnRatio {E : Type} [Field E] [CMType E] [WeilData E]
    {levelModulus m : ℕ} (χ₀ χ : AutChar E) (gap : ℕ)
    (allowed : Set (FinPlace E)) (t i j : ℕ)
    (ϑ : ClassField.MFoldTwist E levelModulus m) : ℝ :=
  liftCharacterNormRatioProd χ₀ χ gap allowed t (i + 1) (j + 1) ϑ

/-- The two untwisted lift characters of the square have a critical pair whose
weight is the sum of the two lift weights and whose evaluation point is `t`. -/
noncomputable def squarePair {E : Type} [Field E] [CMType E] [WeilData E]
    {χ₀ χ : AutChar E} {κ : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (halfGap t a b : ℕ) (allowed : Set (FinPlace E)) (weightUpper : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (κ v) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (hOff : ∀ w ∉ allowed, ω w = 1)
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_cap : ∀ v, ((liftWeightAt (κ v) halfGap (b + 1) +
      liftWeightAt (κ v) halfGap (a + 1) : ℕ) : ℝ) ≤ weightUpper) :
    ClassField.CriticalPair E allowed t weightUpper :=
  liftCharacterCriticalPair halfGap t (a + 1) (b + 1) allowed weightUpper
    h₀ hχ hOff ht h_half h_cap

/-- The ratio for a turn is ramified when the critical pair has the product
character of the two stages and is evaluated at the prescribed point. -/
lemma isRamifiedRatio_turnRatio {E : Type} [Field E] [CMType E] [WeilData E]
    {levelModulus m t i j : ℕ} {allowed : Set (FinPlace E)} {weightUpper : ℝ}
    (χ₀ χ : AutChar E) (gap : ℕ)
    (p : ClassField.CriticalPair E allowed t weightUpper) (h_ram : p.IsRamified)
    (hz : p.z = t)
    (h_char : p.character = untwistedLiftChar χ₀ χ gap (i + 1) * untwistedLiftChar χ₀ χ gap (j + 1))
    (hj : j < m) :
    ClassField.IsRamifiedRatio allowed t weightUpper (turnRatio (levelModulus := levelModulus) (m := m)
      χ₀ χ gap allowed t i j) := by
  refine ⟨p, ⟨j + 1, Nat.succ_pos j, hj⟩, h_ram, fun ϑ ↦ ?_⟩
  rw [hz, h_char]
  rfl

open Fintype in
/-- The half-rank adjustments on two sides of a square combine to the rank twist
of the product of the lift characters. The tame twist occurs on the vertical side. -/
private lemma liftChar_mul_liftChar_eq_rankTwist {E : Type} [Field E] [CMType E] [WeilData E]
    {levelModulus m : ℕ} (χ₀ χ : AutChar E) (gap : ℕ)
    (ϑ : ClassField.MFoldTwist E levelModulus m) (z : Bool) (a b : ℕ)
    (p q n : Type) [Fintype p] [Fintype q] [Fintype n]
    (h_half : (card p + (!z).toNat) / 2 + (card q + z.toNat) / 2 = card n / 2) :
    (liftChar χ₀ χ gap (bif z then ϑ.pow (a + 1) else ClassField.TameChar.one) (a + 1) *
        WeilData.upsilonU1 ^ ((card p + (!z).toNat) / 2)) *
      (liftChar χ₀ χ gap (bif !z then ϑ.pow (b + 1) else ClassField.TameChar.one) (b + 1) *
        WeilData.upsilonU1 ^ ((card q + z.toNat) / 2)) =
      rankTwist (untwistedLiftChar χ₀ χ gap (a + 1) * untwistedLiftChar χ₀ χ gap (b + 1) *
        ϑ.toAutChar ^ ((if z then a else b) + 1)) n := by
  rw [rankTwist, ← h_half]
  cases z
  all_goals
    simp only [liftChar_eq, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false,
      Bool.toNat_true, Bool.toNat_false, ite_true, ite_false, Bool.false_eq_true]
    simp only [ClassField.TameChar.pow_toAutChar]
    simp only [ClassField.MFoldTwist.toAutChar, ClassField.Twist.toAutChar,
      ClassField.TameChar.toAutChar, pow_add]
    ac_rfl

/-- The stage of the side carrying the twist in a grid square. -/
def gridSquareTwistedStage {m a b : ℕ} (z : Bool) (ha : a < m) (hb : b < m) : Set.Icc 1 m :=
  ⟨(if z then a else b) + 1, Nat.succ_pos _, Nat.succ_le_of_lt (by
    cases z
    · exact hb
    · exact ha)⟩

/-- The stage of the other side in the grid square. -/
abbrev gridSquareUntwistedStage {m a b : ℕ} (z : Bool) (ha : a < m) (hb : b < m) : Set.Icc 1 m :=
  gridSquareTwistedStage (!z) ha hb

/-- The two stages add to the same exponent in both halves of the grid. -/
lemma gridSquare_stageSum {m a b : ℕ} (z : Bool) (ha : a < m) (hb : b < m) :
    ((gridSquareTwistedStage z ha hb : ℕ) + (gridSquareUntwistedStage z ha hb : ℕ) : ℤ) =
      (a + 1 + (b + 1) : ℤ) := by
  cases z <;> simp [gridSquareTwistedStage, Nat.cast_add, add_comm]

open Fintype in
/-- The grid ranks and negative-sign counts give the two square equalities. -/
lemma gridSquare_rank_eq_and_negCount_eq
    {ι : ℕ → ℕ → Type} [∀ i j, Fintype (ι i j)]
    {s : ∀ i j, ι i j → ℤˣ} {m a b t baseRank : ℕ} (z : Bool) (ht : 0 < t)
    (h_card : ∀ i j, card (ι i j) = baseRank + z.toNat + i * (t + z.toNat) + j * (t - z.toNat))
    (h_neg : ∀ i j, negCount (s i j) = (m - j + z.toNat) / 2) :
    card (ι (a + 1) (b + 1)) = card (ι a b) + 2 * t ∧
      negCount (Sum.elim (s a (b + 1)) (s (a + 1) b)) =
        negCount (s (a + 1) (b + 1)) + negCount (s a b) := by
  constructor
  · cases z <;> simp [h_card, Nat.add_mul, Nat.mul_add] <;> omega
  · simp only [negCount_sumElim, h_neg]

/-- Every exponent obtained by adding two successive stage indices is
nonzero and has absolute value at most twice the path length. -/
lemma HasWeightZeroAndPowerTameSupport.turnPowers_of_two_mul_le
    {E : Type} [Field E] [CMType E] {χ : AutChar E}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {chosen : Set (FinPlace E)}
    {m N : ℕ}
    (h : HasWeightZeroAndPowerTameSupport χ ω chosen {n : ℤ | n ≠ 0 ∧ n.natAbs ≤ N})
    (hN : 2 * m ≤ N) :
    HasWeightZeroAndPowerTameSupport χ ω chosen
      {n | ∃ i j : ℕ, i < m ∧ j < m ∧ n = (i + 1 + (j + 1) : ℤ)} := by
  refine h.mono_powers ?_
  rintro n ⟨i, j, hi, hj, rfl⟩
  exact ⟨by omega, by omega⟩

end ThetaLift

end
