module

public import AutomorphicTheory.ThetaLift.Chains.VolumeReciprocal
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.LowerBound.Chain.Moduli
public import New.ThetaLift.LowerRow.RowChainLift
public import New.NumberTheory.PrimeSums.PrimeSumRemainder

/-!
# Normalized reciprocal of the chain determinant
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

namespace ClassField.MFoldTwist

/-- Every admissible power of the trivial multiple twist is the trivial twist. -/
lemma one_powTwist {E : Type} [Field E] [CMType E] {level m : ℕ}
    (j : Set.Icc 1 m) : (1 : MFoldTwist E level m).powTwist j = 1 := by
  apply Twist.toTameChar_injective
  exact TameChar.one_pow j.val

end ClassField.MFoldTwist

namespace ThetaLift

open Finset

/-- The chain factor at the trivial twist is one if the inter-stage
quotient characters and evaluation points come from critical pairs.
Formerly `New.Data.chainNormQRatioFactor_one` supplied the standard critical pairs. -/
lemma chainNormQRatioFactor_one_of_criticalPairs
    {E : Type} [Field E] [CMType E] {m t : ℕ} (e : ℤ)
    {M : Set (FinPlace E)} {weightUpper : ℝ} (χ : ℕ → AutChar E)
    (pairs : Set.Icc 1 m → CriticalPair E M t weightUpper) (h_finite : M.Finite)
    (h_char : ∀ n i, (pairs n).character = χ (i + n.val) / χ i)
    (h_z : ∀ n, (pairs n).z = t) :
    chainNormQRatioFactor m t e 1 M ∅ χ = 1 := by
  refine chainNormQRatioFactor_one_of_ratioProd_eq_one m t e M χ fun i _ j hj ↦ ?_
  obtain ⟨h_lt, h_le⟩ := mem_Ioc.1 hj
  let n : Set.Icc 1 m := ⟨j - i, Nat.sub_pos_of_lt h_lt, (Nat.sub_le j i).trans h_le⟩
  have h_index : i + n.val = j := Nat.add_sub_of_le h_lt.le
  have h_character : (pairs n).character = χ j / χ i := (h_char n i).trans (by rw [h_index])
  rw [← h_character]
  have h_ratio := (pairs n).character.lValueNormRatioProd_one_empty M (pairs n).z fun z hz ↦
    (pairs n).hasWeight.inv.L_ne_zero h_finite (neg_ne_zero.2 (pairs n).neg_negWeight_ne_zero)
      (by exact_mod_cast (mem_Icc.1 hz).1)
  simpa only [h_z n] using h_ratio

/-- At the trivial twist, the reciprocal chain factor is one for the characters of a
lift tower. The critical pairs come from the stage spacing and have nonzero
critical values on the finite set of allowed places.
Formerly `New.Data.chainNormQRatioFactor_one` used the standard tower and its quotient pairs. -/
lemma chainNormQRatioFactor_one_of_liftCharacters
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} (h_finite : allowed.Finite)
    (χ₀ χ : AutChar E) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (hχ : χ.HasWeight 0 ω) (hω : ∀ w ∉ allowed, ω w = 1)
    {m t gap : ℕ} (ht : 1 ≤ t) (h_gap : t ≤ gap) {weightUpper : ℝ}
    (h_upper : ((m * gap : ℕ) : ℝ) ≤ weightUpper) (e : ℤ) :
    chainNormQRatioFactor m t e 1 allowed ∅ (untwistedLiftChar χ₀ χ gap) = 1 := by
  let pair (n : Set.Icc 1 m) : CriticalPair E allowed t weightUpper :=
    liftCharacterQuotientPair χ ω hχ hω t gap n.val ht
      (h_gap.trans (Nat.le_mul_of_pos_left _ n.2.1))
      (by
        grw [n.2.2]
        exact h_upper)
  exact chainNormQRatioFactor_one_of_criticalPairs e (untwistedLiftChar χ₀ χ gap) pair h_finite
    (fun n i ↦ quotientPair_character χ₀ χ gap i n.val) (fun _ ↦ rfl)

end ThetaLift

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters} {D : Data P}

/-- The summed logarithmic bound for the scalar in the chain determinant ratio, before raising it to the
target dimension. There are `m.choose 2` pairs and at most `t` factors per pair. -/
noncomputable def chainDeterminantRatioScalarLogBound (D : Data P) : ℝ :=
  ThetaLift.chainRatioScalarLogBound D.m D.t D.x₁

end New.Data
