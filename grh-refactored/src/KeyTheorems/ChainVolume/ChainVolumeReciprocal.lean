module

public import AutomorphicTheory.ThetaLift.Chains.VolumeReciprocal
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs

/-!
# Normalized reciprocal of the chain determinant

The inter-stage critical pairs give the value of the chain ratio at the trivial twist.
-/

open ClassField NumberFields

@[expose] public section


open Exchange


namespace ThetaLift

open Finset

/-- The chain factor at the trivial twist is one if the inter-stage
quotient characters and evaluation points come from critical pairs.
Formerly `AdmissibleData.chainNormQRatioFactor_one` supplied the standard critical pairs. -/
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

end ThetaLift
