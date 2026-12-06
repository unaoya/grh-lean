module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Inverse ratio bounds for a twist at a fixed embedding
-/

open NumberFields NumberField ProductFormula

@[expose] public section


namespace ClassField

/-- At `ι`, the twist has prime-to-`p` modulus and the inverse L-value ratios of
ramified critical pairs for all its stage powers have logarithmic bound `b`. -/
structure MFoldTwist.HasInverseRatioBoundAt
    {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}
    (ϑ : MFoldTwist E levelModulus m)
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (ι : PrimePadicIso) (b : ℝ) : Prop where
  /-- The norm of the modulus of `ϑ` is prime to the prime of `ι`. -/
  coprime : Nat.Coprime ι.prime ϑ.normQ
  /-- The bound at `ι` for the inverse ratio of the `j`-th power, with either sign. -/
  norm_inv_ratio_le (j : ↥(Set.Icc 1 m))
    (pair : CriticalPair E allowed pointUpper weightUpper) (s : ℤˣ) (hp : pair.IsRamified) :
    ‖ι.iso (pair.ratio (ϑ.powTwist j).toTameChar s)⁻¹‖ ≤ Real.exp b

end ClassField
