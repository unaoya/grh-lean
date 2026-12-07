module

public import AutomorphicTheory.ThetaLift.Chains.VolumeReciprocal
public import Foundations.LinearAlgebra.General.MatrixMinors.CompressionDeterminant
public import KeyTheorems.ChainVolume.HeckeValues.HeckeValueFactors

/-!
# Gram determinant identity for a single lift

The product of the normalized reciprocal and the squared lift determinant
uses the reference Gram form and the main Hecke factors at the trivial twist.
-/

open ClassField NumberFields

@[expose] public section


open Exchange


namespace ThetaLift

open Module LinearMap Finset _root_.Exchange

/-- The Gram determinant cancels the twisted Hecke comparison in the normalized
reciprocal of a lift with signed critical pairs. The resulting factor uses the
reference pairing and the main-pair test values at the trivial twist. -/
lemma normalizedLiftVolumeReciprocal_mul_normDet_sq
    {E X V : Type} [Field E] [CMType E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {levelModulus pointUpper m k : ℕ} {weightUpper : ℝ} {M : Set (FinPlace E)}
    (pairs : Option ℤˣ → ClassField.CriticalPair E M pointUpper weightUpper)
    (h_points : ∀ i, (pairs i).z = i.elim (mainPairPoint m k) (signPoint m))
    (ϑ : ClassField.Twist E levelModulus) (h_finite : M.Finite)
    (h_disjoint : Disjoint M (ϑ.Q : Set (FinPlace E)))
    (G : ↥(heckeMainIndices m k) → ClassField.Twist E levelModulus → ℂ)
    (hG : ∀ a, G a ϑ * ((pairs none).lowerPoint a).ratio ϑ.toTameChar = G a 1)
    (lift : X →ₗ[ℂ] V) (h_inj : Function.Injective lift)
    (T : End ℂ V) (A : End ℂ X) :
    let base : ℂ := ∏ i : Option ℤˣ, (lValueProd M (pairs i).character⁻¹ (pairs i).z : ℝ)
    let twisted : ℂ := ∏ i : Option ℤˣ, (lValueProd (M ∪ ϑ.Q)
        ((pairs i).character * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (pairs i).z : ℝ)
    base ≠ 0 →
    (∀ x y, inner ℂ (lift x) (T (lift y)) = twisted / base * inner ℂ x (A y)) →
    normalizedLiftVolumeReciprocal lift T ϑ.toAutChar M ϑ.Q
      (LiftHeckeFactors.ofSignedCriticalPairs pairs (fun i ↦ G i ϑ) (lowerExchangeRatioIndices m)) *
        (lift.normDet : ℂ) ^ 2 =
      A.det * (∏ i ∈ (heckeMainIndices m k).attach, G i 1) ^ (2 * finrank ℂ X) := by
  intro base twisted h_base h_inner
  let R := ((ϑ.normQ : ℂ) ^ ClassField.twistModulusNormExponent pairs)⁻¹ *
    ClassField.heckeReciprocalProd (heckeMainIndices m k).attach
      (lowerExchangeRatioIndices m) (fun a ↦ (pairs none).lowerPoint a)
      (fun b ↦ (pairs b.1).lowerPoint b.2) (fun b ↦ b.1.getD 1)
      ϑ (fun a _ ↦ G a) ^ 2
  have h_cancel : R * twisted = (∏ a ∈ (heckeMainIndices m k).attach, G a 1) ^ 2 * base :=
    ClassField.CriticalPair.heckeReciprocalProd_sq_cancel_exchangeProd
      m k pairs h_points ϑ h_finite h_disjoint G hG
  have h_ratio : R * (twisted / base) = (∏ a ∈ (heckeMainIndices m k).attach, G a 1) ^ 2 := by
    rw [← mul_div_assoc, h_cancel, mul_div_cancel_right₀ _ h_base]
  rw [pow_mul]
  simpa only [R, normalizedLiftVolumeReciprocal, LiftHeckeFactors.ofSignedCriticalPairs,
    ClassField.heckeReciprocalProd, ClassField.CriticalPair.ratio,
    ClassField.TameChar.normQ, Finset.attach_eq_univ] using
    MatrixAlgebra.det_compressToRange_mul_pow_mul_normDet_sq lift h_inj T A h_inner h_ratio

end ThetaLift
