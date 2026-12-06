module

public import KeyTheorems.ChainVolume.AuxiliaryForms.LogBounds
public import KeyTheorems.ChainVolume.ChainVolumeBounds
public import KeyTheorems.ChainVolume.AuxiliaryForms.TurnPeriodTransfer
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.TwistRatioBounds

/-!
# Logarithmic bounds for the inverse of the auxiliary scalar

Ramified critical-pair ratios control the inverse squared norm at each embedding.
The split-prime residue group orders control the sum of these logarithmic bounds.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil

@[expose] public section


open ThetaLift.Exchange

open ThetaLift.Rows

open Rows

namespace ThetaLift

open AutChar Finset Real SchurModule

/-- The inverse squared norm of a scalar with the turn-ratio product formula
is bounded by the sum of the pointwise inverse-ratio bounds. -/
lemma norm_padic_inv_sq_le_of_turnRatio_product
    {E : Type} [Field E] [CMType E] [WeilData E] {levelModulus m t halfGap : ℕ}
    {allowed : Set (FinPlace E)} {weightUpper : ℝ}
    {χ₀ χ : AutChar E} {κ : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (κ v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω allowed
      {n | ∃ i j : ℕ, i < m ∧ j < m ∧ n = (i + 1 + (j + 1) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_cap : ∀ i < m, ∀ j < m, ∀ v,
      ((liftWeightAt (κ v) halfGap (j + 1) + liftWeightAt (κ v) halfGap (i + 1) : ℕ) : ℝ) ≤
        weightUpper)
    {γ : MFoldTwist E levelModulus m → ℂ} {k : ℤ}
    (hγ_norm : ∀ ϑ, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (k / 2 : ℝ) *
      ∏ i ∈ range m, ∏ j ∈ range m, turnRatio χ₀ χ (2 * halfGap) allowed t i j ϑ)
    (ι : PrimePadicIso) (ϑ : MFoldTwist E levelModulus m) {ratioLog : ℝ}
    (hϑ : ϑ.HasInverseRatioBoundAt (allowed := allowed) (pointUpper := t)
      (weightUpper := weightUpper) ι ratioLog) :
    ‖ι.iso ((‖γ ϑ‖ : ℂ) ^ 2)⁻¹‖ ≤
      exp (auxiliaryScalarInverseNormSqLogBound m t ratioLog) := by
  have h_point (ij : ℕ × ℕ) (hij : ij ∈ range m ×ˢ range m) (z : ℕ) (hz : z ∈ Icc 1 t) :
      ‖ι.iso (((untwistedLiftChar χ₀ χ (2 * halfGap) (ij.1 + 1) *
        untwistedLiftChar χ₀ χ (2 * halfGap) (ij.2 + 1)).lValueNormRatio
        (ϑ.toAutChar ^ (ij.2 + 1)) allowed ϑ.Q z : ℂ)⁻¹)‖ ≤
        exp ratioLog := by
    have hi := mem_range.1 (mem_product.1 hij).1
    have hj := mem_range.1 (mem_product.1 hij).2
    let j : ↥(Set.Icc 1 m) := ⟨ij.2 + 1, by omega, by omega⟩
    let p := squarePair halfGap t ij.1 ij.2 allowed weightUpper h₀ h_level.hasWeight
      h_level.eq_one_off ht h_half (h_cap ij.1 hi ij.2 hj)
    have h_ram : p.IsRamified :=
      h_level.pow_ne_one_iff _ ⟨ij.1, ij.2, hi, hj, rfl⟩
    have hz' : z ∈ Set.Icc 1 p.z := mem_Icc.1 hz
    exact p.norm_padic_inv_lValueNormRatio_le_of_lowerPoint ι ϑ j hz' rfl
      (hϑ.norm_inv_ratio_le j (p.lowerPoint z) 1 h_ram)
  have h := AutChar.norm_padic_inv_mul_lValueNormRatioProd_le ι
    (range m ×ˢ range m) ϑ.toAutChar
    (fun ij ↦ untwistedLiftChar χ₀ χ (2 * halfGap) (ij.1 + 1) *
      untwistedLiftChar χ₀ χ (2 * halfGap) (ij.2 + 1))
    allowed ϑ.Q (fun ij ↦ ij.2 + 1) (fun _ ↦ t) k
    (fun _ _ ↦ ratioLog) hϑ.coprime h_point
  have hγ_inv : ‖ι.iso (‖γ ϑ‖ : ℂ)⁻¹‖ ≤ exp (m * m * (t * ratioLog)) := by
    simpa only [hγ_norm, turnRatio, ClassField.TameChar.pow_toAutChar, ClassField.TameChar.pow_Q,
      ClassField.MFoldTwist.toAutChar, ClassField.Twist.toAutChar,
      ClassField.TameChar.normQ, prod_product, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, card_product, card_range, Nat.cast_mul] using h
  rw [← inv_pow, map_pow, norm_pow]
  calc
    _ ≤ exp (m * m * (t * ratioLog)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hγ_inv 2
    _ = _ := by
      rw [auxiliaryScalarInverseNormSqLogBound, ← exp_nat_mul]
      norm_num

open Finset Real in
/-- Sum the inverse squared auxiliary-scalar bounds using the geometric
ramification allowance and the product of the residue group orders. -/
lemma sum_auxiliaryScalarInverseLocalLogBound_le_of_splitPrimeProductNorm
    {P : Parameters} {s rank : ℕ} {a : NumberField.RingOfIntegers (P.E s)}
    {q : Fin 2 → ℕ}
    (h_splitNorm : P.IsSplitPrimeProductNorm s q a)
    (h_rank : 1 ≤ rank) {coefficient budget : ℝ} (h_coeff : 8 ≤ coefficient)
    (h_budget : coefficient * log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank) + 2 ≤
      budget)
    (m t : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, 2 * ((m : ℝ) * m * (t * GoodTwists.Selmer.inverseRatioLogAtPrime p q ((1 / 2) ^ p))) ≤
      auxiliaryScalarInverseNormSqLogBound m t budget := by
  have h_ratio := (GoodTwists.Selmer.sum_inverseRatioLogAtPrime_le_residueLinearGroupOrder
    h_splitNorm h_rank h_coeff T hT).trans h_budget
  simp only [auxiliaryScalarInverseNormSqLogBound, ← mul_sum]
  gcongr

end ThetaLift
