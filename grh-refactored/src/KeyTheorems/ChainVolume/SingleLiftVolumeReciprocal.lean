module

public import KeyTheorems.ChainVolume.ComparisonOperators.ArchimedeanLogBounds
public import AutomorphicTheory.ThetaLift.Chains.VolumeReciprocal
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios

/-!
# The normalized single-lift reciprocal at the trivial twist

The lower Hecke values are nonzero for signed critical pairs. At the trivial
twist the lower factors drop out, leaving the compressed determinant and the
main Hecke factors. The archimedean comparison allowance measures the cost
of the comparison operator in subsequent determinant bounds.
-/

open ClassField NumberFields

@[expose] public section


open Exchange


namespace ThetaLift

open Module LinearMap Finset

/-- Every lower factor of a signed critical-pair family is evaluated at a
nonzero untwisted L-value. -/
lemma LiftHeckeFactors.lower_lValue_ne_zero_ofSignedCriticalPairs
    {E A : Type} [Field E] [CMType E] {M : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ}
    (pairs : Option ℤˣ → CriticalPair E M pointUpper weightUpper)
    (main : A → ℂ) (lower : Finset (Σ _ : Option ℤˣ, ℕ)) (hM : M.Finite) :
    let H := LiftHeckeFactors.ofSignedCriticalPairs pairs main lower
    ∀ i ∈ H.lower, (H.pair i).1⁻¹.L M (H.pair i).2 ≠ 0 := by
  intro _ i _
  let p := (pairs i.1).lowerPoint i.2
  exact p.hasWeight.inv.L_ne_zero hM (neg_ne_zero.2 p.neg_negWeight_ne_zero) p.one_le_cast_z

/-- For the trivial twist, only the main Hecke factors remain in the normalized
reciprocal, since the remaining ratios at that twist equal one. -/
lemma normalizedLiftVolumeReciprocal_one_eq
    {E X V A B : Type} [Field E] [CMType E] [Fintype A]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : X →ₗ[ℂ] V) (T : End ℂ V) (M : Set (FinPlace E)) (H : LiftHeckeFactors E A B)
    (h_lower : ∀ i ∈ H.lower, (H.pair i).1⁻¹.L M (H.pair i).2 ≠ 0) :
    normalizedLiftVolumeReciprocal u T 1 M ∅ H =
      (MatrixAlgebra.compressToRange u T).det * ((∏ i, H.main i) ^ 2) ^ finrank ℂ X := by
  have h_ratios : (∏ i ∈ H.lower,
      (((H.pair i).1.lValueNormRatio 1 M ∅ (H.pair i).2 : ℝ) : ℂ)⁻¹) = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    simp [ClassField.AutChar.lValueNormRatio, h_lower i hi]
  rw [normalizedLiftVolumeReciprocal]
  simp only [prod_empty, Nat.cast_one, one_pow, inv_one, one_mul, one_zpow, Finset.coe_empty,
    h_ratios, mul_one]

/-- At the trivial twist, the normalized reciprocal is nonzero when the
comparison pairing is nonzero on each nonzero vector and the main factors
are nonzero. -/
lemma normalizedLiftVolumeReciprocal_one_ne_zero
    {E X V A B : Type} [Field E] [CMType E] [Fintype A]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : X →ₗ[ℂ] V) (T : End ℂ V) (M : Set (FinPlace E)) (H : LiftHeckeFactors E A B)
    (h_inj : Function.Injective u)
    (h_inner : ∀ x : X, x ≠ 0 → inner ℂ (u x) (T (u x)) ≠ 0)
    (h_main : ∀ i, H.main i ≠ 0)
    (h_lower : ∀ i ∈ H.lower, (H.pair i).1⁻¹.L M (H.pair i).2 ≠ 0) :
    normalizedLiftVolumeReciprocal u T 1 M ∅ H ≠ 0 := by
  rw [normalizedLiftVolumeReciprocal_one_eq u T M H h_lower]
  exact mul_ne_zero (MatrixAlgebra.det_compressToRange_ne_zero_of_inner_ne_zero u h_inj T h_inner)
    (pow_ne_zero _ (pow_ne_zero _ (prod_ne_zero_iff.2 fun i _ ↦ h_main i)))


/-- The archimedean comparison allowance for the specified places, steps and height.
One carrier allowance bounds the carrier contribution, another bounds the squared gluing
scale, and the third bounds the remaining gluing and frame terms together. -/
noncomputable abbrev comparisonOperatorArchLogBound
    (infinitePlaces steps : ℕ) (height logHeight : ℝ) : ℝ :=
  3 * carrierArchLogBound infinitePlaces steps height logHeight

end ThetaLift
